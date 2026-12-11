import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.CoarseMeshCheck
import Conjectures.Goldbach.ChenProgressionsNThirtieth.CoarseSwitch89
import Conjectures.Goldbach.ChenProgressionsNThirtieth.CoarseAnalyticAux

namespace CoarseAnalyticB

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

/-! ### 1. Truncated power basis and real-valued spline evaluation -/

/-- Truncated power atom `E_{m, a}(y) = 1_{y > a} * (y - a)^m / m!`. -/
noncomputable def truncPow (m a : ℕ) (y : ℝ) : ℝ :=
  if (a : ℝ) < y then (y - (a : ℝ)) ^ m / (Nat.factorial m : ℝ) else 0

theorem intervalIntegrable_of_measurable_bdd {f : ℝ → ℝ} {a b : ℝ}
    (hm : Measurable f) (hb : ∃ C : ℝ, ∀ x ∈ Set.uIcc a b, |f x| ≤ C) :
    IntervalIntegrable f volume a b := by
  rcases hb with ⟨C, hC⟩
  rw [intervalIntegrable_iff]
  have hfin : volume (Set.uIoc a b) ≠ ⊤ := by
    rw [Set.uIoc]
    exact measure_Ioc_lt_top.ne
  refine (integrableOn_const (C := max C 0) (hs := hfin)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Real.norm_eq_abs]
  exact (hC x (Set.uIoc_subset_uIcc hx)).trans (le_max_left C 0)

theorem intervalIntegrable_eq {f g : ℝ → ℝ} {a b : ℝ}
    (h : IntervalIntegrable f volume a b) (heq : ∀ u, f u = g u) :
    IntervalIntegrable g volume a b := by
  have : f = g := funext heq
  rwa [← this]

theorem truncPow_eq_zero_of_le (m a : ℕ) {y : ℝ} (hy : y ≤ (a : ℝ)) :
    truncPow m a y = 0 := by
  unfold truncPow
  simp [not_lt.mpr hy]

theorem truncPow_eq_zero_of_nonpos (m a : ℕ) {y : ℝ} (hy : y ≤ 0) :
    truncPow m a y = 0 :=
  truncPow_eq_zero_of_le m a (hy.trans (Nat.cast_nonneg a))

theorem truncPow_zero (a : ℕ) (y : ℝ) :
    truncPow 0 a y = if (a : ℝ) < y then 1 else 0 := by
  unfold truncPow
  simp

theorem truncPow_one (a : ℕ) (y : ℝ) :
    truncPow 1 a y = max (y - (a : ℝ)) 0 := by
  unfold truncPow
  split_ifs with h
  · simp [max_eq_left (sub_nonneg.mpr h.le)]
  · have hle : y - (a : ℝ) ≤ 0 := sub_nonpos.mpr (not_lt.mp h)
    simp [max_eq_right hle]

theorem measurable_truncPow (m a : ℕ) : Measurable (truncPow m a) := by
  unfold truncPow
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_const measurable_id
  · fun_prop

theorem truncPow_bdd (m a : ℕ) (c d : ℝ) :
    ∃ C : ℝ, ∀ y ∈ Set.uIcc c d, |truncPow m a y| ≤ C := by
  set M : ℝ := max |c| |d| + (a : ℝ)
  have hM : 0 ≤ M := by
    dsimp [M]
    have h1 : 0 ≤ max |c| |d| := le_trans (abs_nonneg c) (le_max_left _ _)
    have h2 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    linarith
  refine ⟨M ^ m / (Nat.factorial m : ℝ), fun y hy => ?_⟩
  unfold truncPow
  split_ifs with h
  · have hy_abs : |y| ≤ max |c| |d| := by
      rw [Set.mem_uIcc] at hy
      rw [abs_le]
      have hc : -max |c| |d| ≤ c ∧ c ≤ max |c| |d| := by
        have hca := abs_le.mp (le_max_left |c| |d|)
        exact ⟨hca.1, hca.2⟩
      have hd : -max |c| |d| ≤ d ∧ d ≤ max |c| |d| := by
        have hda := abs_le.mp (le_max_right |c| |d|)
        exact ⟨hda.1, hda.2⟩
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have hya_nn : 0 ≤ y - (a : ℝ) := by linarith
    have hya_le : y - (a : ℝ) ≤ M := by
      have hy_le : y ≤ max |c| |d| := (abs_le.mp hy_abs).2
      dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) a]
    have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
    rw [abs_of_nonneg (div_nonneg (pow_nonneg hya_nn m) hfact_pos.le)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hya_nn hya_le m) hfact_pos.le
  · rw [abs_zero]
    positivity

/-- Real-valued linear evaluation functional on `ChenCoarse.Spline`. -/
noncomputable def evalSplineR (f : ℕ → ℕ → ℝ) : ChenCoarse.Spline → ℝ
  | [] => 0
  | t :: rest => (t.2.2 : ℝ) * f t.1 t.2.1 + evalSplineR f rest

private lemma foldl_add_initR {α : Type} (g : α → ℝ) (xs : List α) (a : ℝ) :
    xs.foldl (fun acc x => acc + g x) a = a + xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (a + g x), ih (g x), add_assoc]

theorem evalSplineR_cast_evalPoly (f : ℕ → ℕ → ℤ) (p : ChenCoarse.Spline) :
    (ChenCoarse.evalPoly f p : ℝ) = evalSplineR (fun i j => (f i j : ℝ)) p := by
  induction p with
  | nil => simp [ChenCoarse.evalPoly, evalSplineR]
  | cons t ts ih =>
    simp only [ChenCoarse.evalPoly, evalSplineR, Int.cast_add, Int.cast_mul, ih]

theorem evalSplineR_congr {f1 f2 : ℕ → ℕ → ℝ} {p : ChenCoarse.Spline}
    (h : ∀ t ∈ p, f1 t.1 t.2.1 = f2 t.1 t.2.1) :
    evalSplineR f1 p = evalSplineR f2 p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalSplineR]
    rw [h t (by simp), ih fun u hu => h u (by simp [hu])]

theorem evalSplineR_add_fn (f1 f2 : ℕ → ℕ → ℝ) (p : ChenCoarse.Spline) :
    evalSplineR (fun i j => f1 i j + f2 i j) p = evalSplineR f1 p + evalSplineR f2 p := by
  induction p with
  | nil => simp [evalSplineR]
  | cons t ts ih =>
    simp only [evalSplineR, ih]
    ring

theorem evalSplineR_mul_fn (c : ℝ) (f : ℕ → ℕ → ℝ) (p : ChenCoarse.Spline) :
    evalSplineR (fun i j => c * f i j) p = c * evalSplineR f p := by
  induction p with
  | nil => simp [evalSplineR]
  | cons t ts ih =>
    simp only [evalSplineR, ih]
    ring

theorem evalSplineR_swap (g : ℕ → ℕ → ℕ → ℕ → ℝ) (p q : ChenCoarse.Spline) :
    evalSplineR (fun e a => evalSplineR (fun i j => g e a i j) p) q =
      evalSplineR (fun i j => evalSplineR (fun e a => g e a i j) q) p := by
  induction q with
  | nil =>
    simp only [evalSplineR]
    induction p with
    | nil => rfl
    | cons u us ihu =>
      simp only [evalSplineR, mul_zero, zero_add, ← ihu]
  | cons t ts iht =>
    simp only [evalSplineR, iht, evalSplineR_add_fn, evalSplineR_mul_fn]

theorem evalSplineR_mergePoly (f : ℕ → ℕ → ℝ) (xs ys : ChenCoarse.Spline) :
    evalSplineR f (ChenCoarse.mergePoly xs ys) = evalSplineR f xs + evalSplineR f ys := by
  induction xs generalizing ys with
  | nil => simp [ChenCoarse.mergePoly, evalSplineR]
  | cons a xs ih =>
    change evalSplineR f (ChenCoarse.mergePoly.go a xs (ChenCoarse.mergePoly xs) ys) = _
    induction ys with
    | nil => simp [ChenCoarse.mergePoly.go, evalSplineR]
    | cons b ys ihy =>
      unfold ChenCoarse.mergePoly.go
      split_ifs with h1 h2 h3 h4
      · simp only [evalSplineR, ih]; ring
      · simp only [evalSplineR, ih]; ring
      · have he1 : a.1 = b.1 := Nat.eq_of_beq_eq_true h2
        have he2 : a.2.1 = b.2.1 := Nat.eq_of_beq_eq_true h4
        simp only [evalSplineR, ih, he1, he2]
        have hm : ((Int.add a.2.2 b.2.2 : ℤ) : ℝ) = (a.2.2 : ℝ) + (b.2.2 : ℝ) := by
          change ((a.2.2 + b.2.2 : ℤ) : ℝ) = _
          push_cast; rfl
        rw [hm]; ring
      · simp only [evalSplineR] at ihy ⊢; linarith
      · simp only [evalSplineR] at ihy ⊢; linarith

private theorem evalSplineR_foldl_mergePoly (f : ℕ → ℕ → ℝ) (ls : List ChenCoarse.Spline)
    (acc : ChenCoarse.Spline) :
    evalSplineR f (ls.foldl ChenCoarse.mergePoly acc) =
      evalSplineR f acc + ls.foldl (fun s p => s + evalSplineR f p) 0 := by
  induction ls generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (ChenCoarse.mergePoly acc p), evalSplineR_mergePoly,
        foldl_add_initR (evalSplineR f) ps (evalSplineR f p), add_assoc]

private theorem evalSplineR_mergePairs (f : ℕ → ℕ → ℝ) (ls : List ChenCoarse.Spline) :
    (ChenCoarse.mergePairs ls).foldl (fun s p => s + evalSplineR f p) 0 =
      ls.foldl (fun s p => s + evalSplineR f p) 0 := by
  match ls with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    simp only [ChenCoarse.mergePairs, List.foldl_cons, zero_add]
    rw [foldl_add_initR (evalSplineR f) (ChenCoarse.mergePairs rest)
          (evalSplineR f (ChenCoarse.mergePoly x y)),
        evalSplineR_mergePoly, evalSplineR_mergePairs f rest,
        foldl_add_initR (evalSplineR f) rest (evalSplineR f x + evalSplineR f y)]

private theorem evalSplineR_mergeAllGo (f : ℕ → ℕ → ℝ) (n : ℕ) (ls : List ChenCoarse.Spline) :
    evalSplineR f (ChenCoarse.mergeAllGo n ls) = ls.foldl (fun s p => s + evalSplineR f p) 0 := by
  induction n generalizing ls with
  | zero =>
    simp only [ChenCoarse.mergeAllGo, evalSplineR_foldl_mergePoly, evalSplineR, zero_add]
  | succ n ih =>
    cases ls with
    | nil => simp [ChenCoarse.mergeAllGo, evalSplineR]
    | cons x rest =>
      cases rest with
      | nil => simp [ChenCoarse.mergeAllGo]
      | cons y rest2 =>
        simp only [ChenCoarse.mergeAllGo]
        rw [ih, evalSplineR_mergePairs]

theorem evalSplineR_shiftAtom (f : ℕ → ℕ → ℝ) (p : ChenCoarse.Spline) (e a : ℕ) (v : ℤ) (A B : ℕ) :
    evalSplineR f (ChenCoarse.shiftAtom p e a v A B) =
      evalSplineR (fun i j => if B * (j + a) < A then (v : ℝ) * f (i + e) (j + a) else 0) p := by
  induction p with
  | nil => simp [ChenCoarse.shiftAtom, evalSplineR]
  | cons t ts ih =>
    rcases t with ⟨i, j, w⟩
    simp only [ChenCoarse.shiftAtom]
    by_cases h : B * (j + a) < A
    · have hb : Nat.blt (Nat.mul B (Nat.add j a)) A = true := Nat.blt_eq.mpr h
      simp only [hb, ite_true, h, evalSplineR, ih]
      change ((w * v : ℤ) : ℝ) * f (i + e) (j + a) + _ = _
      push_cast; ring
    · have hb : Nat.blt (Nat.mul B (Nat.add j a)) A = false := by
        cases hq : Nat.blt (Nat.mul B (Nat.add j a)) A
        · rfl
        · exact absurd (Nat.blt_eq.mp hq) h
      simp only [hb, Bool.false_eq_true, ite_false, evalSplineR, ih, h, mul_zero, zero_add]

theorem evalSplineR_convList (f : ℕ → ℕ → ℝ) (p sl : ChenCoarse.Spline) (A B : ℕ) :
    evalSplineR f (ChenCoarse.convList p sl A B) =
      evalSplineR (fun e a => evalSplineR (fun i j => if B * (j + a) < A then f (i + e) (j + a) else 0) p) sl := by
  unfold ChenCoarse.convList
  rw [evalSplineR_mergeAllGo]
  induction sl with
  | nil => simp [evalSplineR]
  | cons t ts ih =>
    simp only [List.map_cons, List.foldl_cons, zero_add, evalSplineR]
    rw [foldl_add_initR (evalSplineR f), ih, evalSplineR_shiftAtom]
    have hpull : ∀ (q : ChenCoarse.Spline) (g : ℕ → ℕ → ℝ) (v : ℝ),
        evalSplineR (fun i j => if B * (j + t.2.1) < A then v * g i j else 0) q =
          v * evalSplineR (fun i j => if B * (j + t.2.1) < A then g i j else 0) q := by
      intro q g v
      induction q with
      | nil => simp [evalSplineR]
      | cons u us ihu =>
        simp only [evalSplineR, ihu]
        split_ifs <;> ring
    rw [hpull p (fun i j => f (i + t.1) (j + t.2.1)) (t.2.2 : ℝ)]

theorem evalSplineR_convList_congr {p1 p2 : ChenCoarse.Spline}
    (h : ∀ f, evalSplineR f p1 = evalSplineR f p2) (sl : ChenCoarse.Spline) (A B : ℕ) :
    ∀ f, evalSplineR f (ChenCoarse.convList p1 sl A B) =
      evalSplineR f (ChenCoarse.convList p2 sl A B) := by
  intro f
  rw [evalSplineR_convList, evalSplineR_convList]
  have hfn : (fun e a => evalSplineR (fun i j => if B * (j + a) < A then f (i + e) (j + a) else 0) p1) =
      (fun e a => evalSplineR (fun i j => if B * (j + a) < A then f (i + e) (j + a) else 0) p2) := by
    funext e a; exact h _
  rw [hfn]

theorem evalSplineR_convList_comm (f : ℕ → ℕ → ℝ) (p s1 s2 : ChenCoarse.Spline) (A B : ℕ) :
    evalSplineR f (ChenCoarse.convList (ChenCoarse.convList p s1 A B) s2 A B) =
      evalSplineR f (ChenCoarse.convList (ChenCoarse.convList p s2 A B) s1 A B) := by
  rw [evalSplineR_convList, evalSplineR_convList]
  simp only [evalSplineR_convList]
  rw [evalSplineR_swap]
  have h1 : ∀ e1 a1 e2 a2 i j : ℕ,
      (if B * (j + a1) < A then (if B * (j + a1 + a2) < A then f (i + e1 + e2) (j + a1 + a2) else 0) else 0) =
      (if B * (j + a2) < A then (if B * (j + a2 + a1) < A then f (i + e2 + e1) (j + a2 + a1) else 0) else 0) := by
    intro e1 a1 e2 a2 i j
    have he : i + e1 + e2 = i + e2 + e1 := by omega
    have ha : j + a1 + a2 = j + a2 + a1 := by omega
    by_cases hlt : B * (j + a1 + a2) < A
    · have hlt1 : B * (j + a1) < A := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left B (by omega)) hlt
      have hlt2 : B * (j + a2) < A := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left B (by omega)) hlt
      have hlt21 : B * (j + a2 + a1) < A := by rwa [← ha]
      simp [hlt1, hlt2, hlt21, he, ha]
    · have hlt21 : ¬ B * (j + a2 + a1) < A := by rwa [← ha]
      simp [hlt, hlt21]
  have h2 : (fun e1 a1 => evalSplineR (fun e2 a2 => evalSplineR (fun i j =>
      if B * (j + a1) < A then (if B * (j + a1 + a2) < A then f (i + e1 + e2) (j + a1 + a2) else 0) else 0) p) s2) =
      (fun e1 a1 => evalSplineR (fun e2 a2 => evalSplineR (fun i j =>
      if B * (j + a2) < A then (if B * (j + a2 + a1) < A then f (i + e2 + e1) (j + a2 + a1) else 0) else 0) p) s2) := by
    funext e1 a1; congr 1; funext e2 a2; congr 1; funext i j; exact h1 e1 a1 e2 a2 i j
  rw [← h2]

theorem evalSplineR_foldl_convList_cons (f : ℕ → ℕ → ℝ) (sl : ChenCoarse.Spline)
    (rest : List ChenCoarse.Spline) (A B : ℕ) :
    evalSplineR f ((sl :: rest).foldl (fun z g => ChenCoarse.convList z g A B) ChenCoarse.initPoly) =
      evalSplineR f (ChenCoarse.convList
        (rest.foldl (fun z g => ChenCoarse.convList z g A B) ChenCoarse.initPoly) sl A B) := by
  have hcongr : ∀ (cs : List ChenCoarse.Spline) {q1 q2 : ChenCoarse.Spline},
      (∀ h, evalSplineR h q1 = evalSplineR h q2) →
      ∀ g, evalSplineR g (cs.foldl (fun acc s => ChenCoarse.convList acc s A B) q1) =
           evalSplineR g (cs.foldl (fun acc s => ChenCoarse.convList acc s A B) q2) := by
    intro cs
    induction cs with
    | nil => intro _ _ hq g; exact hq g
    | cons d ds ihd =>
      intro q1 q2 hq g
      simp only [List.foldl_cons]
      exact ihd (evalSplineR_convList_congr hq d A B) g
  have hstep : ∀ (u : List ChenCoarse.Spline) (p : ChenCoarse.Spline) (g : ℕ → ℕ → ℝ),
      evalSplineR g (u.foldl (fun acc s => ChenCoarse.convList acc s A B) (ChenCoarse.convList p sl A B)) =
      evalSplineR g (ChenCoarse.convList (u.foldl (fun acc s => ChenCoarse.convList acc s A B) p) sl A B) := by
    intro u
    induction u with
    | nil => intros; rfl
    | cons c cs ih =>
      intro p g
      simp only [List.foldl_cons]
      rw [hcongr cs (fun h => evalSplineR_convList_comm h p sl c A B) g]
      exact ih (ChenCoarse.convList p c A B) g
  simp only [List.foldl_cons]
  exact hstep rest ChenCoarse.initPoly f

/-- Degree-`k` spline evaluation `∑ w * E_{k + i - 1, j}(y)`. -/
noncomputable def evalSplineK (k : ℕ) (p : ChenCoarse.Spline) (y : ℝ) : ℝ :=
  evalSplineR (fun i j => truncPow (k + i - 1) j y) p

/-- Upper bound `t.1 ≤ d` on all atom degree exponents in a spline. -/
def SplineDegLe (d : ℕ) (p : ChenCoarse.Spline) : Prop :=
  ∀ t ∈ p, t.1 ≤ d

theorem splineDegLe_initPoly : SplineDegLe 0 ChenCoarse.initPoly := by
  intro t ht
  simp [ChenCoarse.initPoly] at ht
  rcases ht with rfl
  exact le_rfl

private lemma splineDegLe_splineLoop (val : ℕ → ℤ) (n i : ℕ) (l prev : ℤ) :
    SplineDegLe 1 (ChenCoarse.splineLoop val n i l prev) := by
  induction n generalizing i l prev with
  | zero =>
    intro t ht
    unfold ChenCoarse.splineLoop at ht
    split_ifs at ht
    · simp at ht
    · simp at ht; rcases ht with rfl; exact le_rfl
  | succ n ih =>
    intro t ht
    unfold ChenCoarse.splineLoop at ht
    dsimp only at ht
    split_ifs at ht
    · exact ih (i + 1) (val (i + 1)) (val (i + 1) - l) t ht
    · rcases List.mem_cons.mp ht with rfl | hmem
      · exact le_rfl
      · exact ih (i + 1) (val (i + 1)) (val (i + 1) - l) t hmem

theorem splineDegLe_spline (L U : ℕ) (val : ℕ → ℤ) :
    SplineDegLe 1 (ChenCoarse.spline L U val) := by
  intro t ht
  unfold ChenCoarse.spline at ht
  split_ifs at ht
  · simp at ht
  · rcases List.mem_cons.mp ht with rfl | ht1
    · omega
    · rcases List.mem_cons.mp ht1 with rfl | ht2
      · omega
      · exact splineDegLe_splineLoop val (U - L) L (val L) 0 t ht2

theorem splineDegLe_recip (h i : ℕ) (lower : Bool) :
    SplineDegLe 1 (ChenCoarse.recip h i lower) := by
  unfold ChenCoarse.recip
  exact splineDegLe_spline _ _ _

theorem splineDegLe_kernel (q : ℕ) (lower : Bool) :
    SplineDegLe 1 (ChenCoarse.kernel q lower) := by
  unfold ChenCoarse.kernel
  exact splineDegLe_spline _ _ _

private lemma splineDegLe_mergePoly {d : ℕ} {xs ys : ChenCoarse.Spline}
    (hx : SplineDegLe d xs) (hy : SplineDegLe d ys) :
    SplineDegLe d (ChenCoarse.mergePoly xs ys) := by
  induction xs generalizing ys with
  | nil => simpa [ChenCoarse.mergePoly] using hy
  | cons a xs ih =>
    have ha : a.1 ≤ d := hx a (by simp)
    have hxs : SplineDegLe d xs := fun t ht => hx t (by simp [ht])
    change SplineDegLe d (ChenCoarse.mergePoly.go a xs (ChenCoarse.mergePoly xs) ys)
    induction ys with
    | nil =>
      intro t ht
      simp only [ChenCoarse.mergePoly.go] at ht
      exact hx t ht
    | cons b ys ihy =>
      have hb : b.1 ≤ d := hy b (by simp)
      have hys : SplineDegLe d ys := fun t ht => hy t (by simp [ht])
      intro t ht
      unfold ChenCoarse.mergePoly.go at ht
      split_ifs at ht with h1 h2 h3 h4
      · rcases List.mem_cons.mp ht with rfl | hmem
        · exact ha
        · exact ih hxs hy t hmem
      · rcases List.mem_cons.mp ht with rfl | hmem
        · exact ha
        · exact ih hxs hy t hmem
      · rcases List.mem_cons.mp ht with rfl | hmem
        · exact ha
        · exact ih hxs hys t hmem
      · rcases List.mem_cons.mp ht with rfl | hmem
        · exact hb
        · exact ihy hys t hmem
      · rcases List.mem_cons.mp ht with rfl | hmem
        · exact hb
        · exact ihy hys t hmem

private lemma splineDegLe_mergePairs {d : ℕ} : ∀ (qs : List ChenCoarse.Spline),
    (∀ q ∈ qs, SplineDegLe d q) → ∀ q ∈ ChenCoarse.mergePairs qs, SplineDegLe d q
  | [], _, _, hq => by simp [ChenCoarse.mergePairs] at hq
  | [a], hq, q, hmem => by
    simp only [ChenCoarse.mergePairs, List.mem_singleton] at hmem
    subst hmem
    exact hq q (by simp)
  | a :: b :: rest, hq, q, hmem => by
    simp only [ChenCoarse.mergePairs] at hmem
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact splineDegLe_mergePoly (hq a (by simp)) (hq b (by simp))
    · exact splineDegLe_mergePairs rest (fun r hrm => hq r (by simp [hrm])) q hr

private lemma splineDegLe_mergeAllGo {d : ℕ} (n : ℕ) {ls : List ChenCoarse.Spline}
    (h : ∀ p ∈ ls, SplineDegLe d p) :
    SplineDegLe d (ChenCoarse.mergeAllGo n ls) := by
  have hfold : ∀ (qs : List ChenCoarse.Spline) (acc : ChenCoarse.Spline),
      SplineDegLe d acc → (∀ q ∈ qs, SplineDegLe d q) →
      SplineDegLe d (qs.foldl ChenCoarse.mergePoly acc) := by
    intro qs
    induction qs with
    | nil => intro acc hacc _; exact hacc
    | cons q qs ih =>
      intro acc hacc hqs
      exact ih _ (splineDegLe_mergePoly hacc (hqs q (by simp))) (fun r hr => hqs r (by simp [hr]))
  induction n generalizing ls with
  | zero =>
    exact hfold ls [] (fun _ ht => by simp at ht) h
  | succ n ih =>
    cases ls with
    | nil => intro _ ht; simp [ChenCoarse.mergeAllGo] at ht
    | cons x rest =>
      cases rest with
      | nil => exact h x (by simp)
      | cons y rest2 =>
        exact ih (splineDegLe_mergePairs _ h)

private lemma splineDegLe_shiftAtom {d1 d2 : ℕ} {p : ChenCoarse.Spline} (hp : SplineDegLe d1 p)
    {e a : ℕ} (he : e ≤ d2) (v : ℤ) (A B : ℕ) :
    SplineDegLe (d1 + d2) (ChenCoarse.shiftAtom p e a v A B) := by
  induction p with
  | nil => intro _ ht; simp [ChenCoarse.shiftAtom] at ht
  | cons t ts ih =>
    rcases t with ⟨i, j, w⟩
    have hi : i ≤ d1 := hp (i, j, w) (by simp)
    have hts : SplineDegLe d1 ts := fun u hu => hp u (by simp [hu])
    intro u hu
    simp only [ChenCoarse.shiftAtom] at hu
    split_ifs at hu
    · rcases List.mem_cons.mp hu with rfl | hmem
      · change i + e ≤ d1 + d2; omega
      · exact ih hts u hmem
    · exact ih hts u hu

theorem splineDegLe_convList {d1 d2 : ℕ} {p sl : ChenCoarse.Spline}
    (hp : SplineDegLe d1 p) (hsl : SplineDegLe d2 sl) (A B : ℕ) :
    SplineDegLe (d1 + d2) (ChenCoarse.convList p sl A B) := by
  unfold ChenCoarse.convList
  refine splineDegLe_mergeAllGo 8 fun q hq => ?_
  rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
  exact splineDegLe_shiftAtom hp (hsl t ht) t.2.2 A B

theorem splineDegLe_foldl_convList (facs : List ChenCoarse.Spline)
    (hfacs : ∀ f ∈ facs, SplineDegLe 1 f) (A B : ℕ) :
    SplineDegLe facs.length
      (facs.foldl (fun z f => ChenCoarse.convList z f A B) ChenCoarse.initPoly) := by
  have haux : ∀ (fs : List ChenCoarse.Spline) (d : ℕ) (acc : ChenCoarse.Spline),
      SplineDegLe d acc → (∀ f ∈ fs, SplineDegLe 1 f) →
      SplineDegLe (d + fs.length) (fs.foldl (fun z f => ChenCoarse.convList z f A B) acc) := by
    intro fs
    induction fs with
    | nil => intro d acc hacc _; simpa using hacc
    | cons f rest ih =>
      intro d acc hacc hfs
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (d + 1) (ChenCoarse.convList acc f A B)
        (splineDegLe_convList hacc (hfs f (by simp)) A B)
        (fun g hg => hfs g (by simp [hg]))
      have heq : d + 1 + rest.length = d + (rest.length + 1) := by omega
      rwa [heq] at h1
  simpa using haux facs 0 ChenCoarse.initPoly splineDegLe_initPoly hfacs

theorem dotList_div_eq_evalSplineK {p : ChenCoarse.Spline} {A B k : ℕ}
    (hk : 1 ≤ k) (hB : 0 < B) (hdeg : SplineDegLe k p) :
    (ChenCoarse.dotList p A B k : ℝ) /
      ((B : ℝ) ^ (2 * k - 1) * (ChenCoarse.fact (2 * k - 1) : ℝ)) =
    evalSplineK k p ((A : ℝ) / (B : ℝ)) := by
  rw [ChenCoarse.dotList_eq_evalPoly, evalSplineR_cast_evalPoly, div_eq_mul_inv, mul_comm,
      ← evalSplineR_mul_fn]
  unfold evalSplineK
  refine evalSplineR_congr fun t ht => ?_
  have hi : t.1 ≤ k := hdeg t ht
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hfact_eq : ChenCoarse.fact (2 * k - 1) = Nat.factorial (2 * k - 1) :=
    ChenCoarse.fact_eq_factorial (2 * k - 1)
  have hfact_pos : (0 : ℝ) < (Nat.factorial (2 * k - 1) : ℝ) := by positivity
  rw [hfact_eq]
  unfold ChenCoarse.moment truncPow
  dsimp only
  by_cases hlt : B * t.2.1 < A
  · have hblt : Nat.blt (Nat.mul B t.2.1) A = true := Nat.blt_eq.mpr hlt
    have hltR : (t.2.1 : ℝ) < (A : ℝ) / (B : ℝ) := by
      rw [lt_div_iff₀ hBR]
      have : (B : ℝ) * (t.2.1 : ℝ) < (A : ℝ) := by exact_mod_cast hlt
      linarith
    simp only [hblt, ite_true, hltR]
    set n : ℕ := k + t.1 - 1
    have hn_le : n ≤ 2 * k - 1 := by omega
    have hfact_n : ChenCoarse.fact n = Nat.factorial n := ChenCoarse.fact_eq_factorial n
    have hdvd : Nat.factorial n ∣ Nat.factorial (2 * k - 1) := Nat.factorial_dvd_factorial hn_le
    have hdiv_cast : ((Nat.factorial (2 * k - 1) / Nat.factorial n : ℕ) : ℝ) =
        (Nat.factorial (2 * k - 1) : ℝ) / (Nat.factorial n : ℝ) := by
      rw [Nat.cast_div hdvd (by positivity)]
    have hsub_cast : ((A - B * t.2.1 : ℕ) : ℝ) = (B : ℝ) * ((A : ℝ) / (B : ℝ) - (t.2.1 : ℝ)) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
      push_cast
      field_simp [hBR.ne']
    have hexp : n + (k - t.1) = 2 * k - 1 := by omega
    have hBpow : (B : ℝ) ^ n * (B : ℝ) ^ (k - t.1) = (B : ℝ) ^ (2 * k - 1) := by
      rw [← pow_add, hexp]
    change (((B : ℝ) ^ (2 * k - 1) * (Nat.factorial (2 * k - 1) : ℝ))⁻¹) *
        ((((A - B * t.2.1) ^ n * B ^ (k - t.1) *
          (ChenCoarse.fact (2 * k - 1) / ChenCoarse.fact n) : ℕ) : ℤ) : ℝ) =
      ((A : ℝ) / (B : ℝ) - (t.2.1 : ℝ)) ^ n / (Nat.factorial n : ℝ)
    rw [Int.cast_natCast, hfact_eq, hfact_n]
    push_cast
    rw [hdiv_cast, hsub_cast, mul_pow]
    have hfactn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
    calc ((B : ℝ) ^ (2 * k - 1) * (Nat.factorial (2 * k - 1) : ℝ))⁻¹ *
          ((B : ℝ) ^ n * ((A : ℝ) / (B : ℝ) - (t.2.1 : ℝ)) ^ n * (B : ℝ) ^ (k - t.1) *
            ((Nat.factorial (2 * k - 1) : ℝ) / (Nat.factorial n : ℝ)))
        = ((B : ℝ) ^ (2 * k - 1) * (Nat.factorial (2 * k - 1) : ℝ))⁻¹ *
          (((B : ℝ) ^ n * (B : ℝ) ^ (k - t.1)) * (Nat.factorial (2 * k - 1) : ℝ) *
            (((A : ℝ) / (B : ℝ) - (t.2.1 : ℝ)) ^ n / (Nat.factorial n : ℝ))) := by ring
      _ = ((A : ℝ) / (B : ℝ) - (t.2.1 : ℝ)) ^ n / (Nat.factorial n : ℝ) := by
          rw [hBpow]
          field_simp [hBR.ne', hfact_pos.ne', hfactn_pos.ne']
  · have hnotR : ¬ (t.2.1 : ℝ) < (A : ℝ) / (B : ℝ) := by
      rw [lt_div_iff₀ hBR]
      have : (A : ℝ) ≤ (B : ℝ) * (t.2.1 : ℝ) := by exact_mod_cast (not_lt.mp hlt)
      linarith
    simp [hlt, hnotR]

theorem calcAtList_eq_evalSplineK {facs : List ChenCoarse.Spline} {A B : ℕ}
    (hne : facs ≠ []) (hB : 0 < B) (hfacs : ∀ f ∈ facs, SplineDegLe 1 f) :
    (ChenCoarse.calcAtList facs A B : ℝ) =
      evalSplineK facs.length
        (facs.foldl (fun z f => ChenCoarse.convList z f A B) ChenCoarse.initPoly)
        ((A : ℝ) / (B : ℝ)) /
      (ChenCoarse.precision : ℝ) ^ facs.length := by
  unfold ChenCoarse.calcAtList
  rw [Rat.mkRat_eq_div]
  push_cast
  have hk : 1 ≤ facs.length := List.length_pos_iff.mpr hne
  have hdeg := splineDegLe_foldl_convList facs hfacs A B
  rw [← dotList_div_eq_evalSplineK hk hB hdeg]
  rw [div_div]

/-! ### 2. Exact piecewise linear evaluation of `ChenCoarse.spline` -/

private lemma evalSplineK_one (p : ChenCoarse.Spline) (y : ℝ) :
    evalSplineK 1 p y = evalSplineR (fun i j => truncPow i j y) p := by
  unfold evalSplineK
  congr 1
  funext i j
  simp

private lemma evalSpline_splineLoop_of_le (val : ℕ → ℤ) (n i : ℕ) (l prev : ℤ)
    {y : ℝ} (hy : y ≤ (i : ℝ)) :
    evalSplineK 1 (ChenCoarse.splineLoop val n i l prev) y = 0 := by
  induction n generalizing i l prev with
  | zero =>
    unfold ChenCoarse.splineLoop
    split_ifs
    · rfl
    · rw [evalSplineK_one]
      simp only [evalSplineR]
      rw [truncPow_eq_zero_of_le 1 i hy]
      ring
  | succ n ih =>
    unfold ChenCoarse.splineLoop
    dsimp only
    have hy1 : y ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
    split_ifs
    · exact ih (i + 1) (val (i + 1)) (val (i + 1) - l) hy1
    · rw [evalSplineK_one]
      simp only [evalSplineR]
      have hrest := ih (i + 1) (val (i + 1)) (val (i + 1) - l) hy1
      rw [evalSplineK_one] at hrest
      rw [hrest, truncPow_eq_zero_of_le 1 i hy]
      ring

private lemma evalSpline_splineLoop_of_ge (val : ℕ → ℤ) (n i : ℕ) (prev : ℤ)
    {y : ℝ} (hy : ((i + n : ℕ) : ℝ) ≤ y) :
    evalSplineK 1 (ChenCoarse.splineLoop val n i (val i) prev) y =
      (val (i + n) : ℝ) - (val i : ℝ) - (prev : ℝ) * (y - (i : ℝ)) := by
  induction n generalizing i prev with
  | zero =>
    have hyi : (i : ℝ) ≤ y := by simpa using hy
    unfold ChenCoarse.splineLoop
    split_ifs with h0
    · have hp : prev = 0 := by simpa using h0
      subst hp
      simp [evalSplineK, evalSplineR]
    · rw [evalSplineK_one]
      simp only [evalSplineR, truncPow_one, max_eq_left (sub_nonneg.mpr hyi)]
      push_cast
      ring
  | succ n ih =>
    have hyi : (i : ℝ) ≤ y := by
      have : (i : ℝ) ≤ ((i + (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ i + (n + 1))
      linarith
    have hy1 : (((i + 1) + n : ℕ) : ℝ) ≤ y := by
      have heq : i + 1 + n = i + (n + 1) := by omega
      rwa [heq]
    have hrest := ih (i + 1) (val (i + 1) - val i) hy1
    have hidx : i + 1 + n = i + (n + 1) := by omega
    rw [hidx] at hrest
    unfold ChenCoarse.splineLoop
    dsimp only
    split_ifs with hm
    · have hmeq : val (i + 1) - val i = prev := by simpa using hm
      rw [hrest, ← hmeq]
      push_cast
      ring
    · rw [evalSplineK_one]
      simp only [evalSplineR, truncPow_one, max_eq_left (sub_nonneg.mpr hyi)]
      rw [evalSplineK_one] at hrest
      rw [hrest]
      push_cast
      ring

private lemma evalSpline_splineLoop_mid (val : ℕ → ℤ) (n i j : ℕ) (prev : ℤ)
    (hij : i ≤ j) (hjn : j < i + n) {y : ℝ} (hy1 : (j : ℝ) ≤ y) (hy2 : y ≤ ((j + 1 : ℕ) : ℝ)) :
    evalSplineK 1 (ChenCoarse.splineLoop val n i (val i) prev) y =
      (val j : ℝ) - (val i : ℝ) + ((val (j + 1) : ℝ) - (val j : ℝ)) * (y - (j : ℝ)) -
      (prev : ℝ) * (y - (i : ℝ)) := by
  induction n generalizing i prev with
  | zero => omega
  | succ n ih =>
    have hyi : (i : ℝ) ≤ y := by
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    unfold ChenCoarse.splineLoop
    dsimp only
    rcases eq_or_lt_of_le hij with rfl | hlt
    · have hrest := evalSpline_splineLoop_of_le val n (i + 1) (val (i + 1)) (val (i + 1) - val i) hy2
      split_ifs with hm
      · have hmeq : val (i + 1) - val i = prev := by simpa using hm
        rw [hrest, ← hmeq]
        push_cast
        ring
      · rw [evalSplineK_one]
        simp only [evalSplineR, truncPow_one, max_eq_left (sub_nonneg.mpr hyi)]
        rw [evalSplineK_one] at hrest
        rw [hrest]
        push_cast
        ring
    · have hrest := ih (i + 1) (val (i + 1) - val i) (by omega) (by omega)
      split_ifs with hm
      · have hmeq : val (i + 1) - val i = prev := by simpa using hm
        rw [hrest, ← hmeq]
        push_cast
        ring
      · rw [evalSplineK_one]
        simp only [evalSplineR, truncPow_one, max_eq_left (sub_nonneg.mpr hyi)]
        rw [evalSplineK_one] at hrest
        rw [hrest]
        push_cast
        ring

theorem evalSpline_spline_zero_of_le (L U : ℕ) (val : ℕ → ℤ) {y : ℝ} (hy : y ≤ (L : ℝ)) :
    evalSplineK 1 (ChenCoarse.spline L U val) y = 0 := by
  unfold ChenCoarse.spline
  split_ifs with hUL
  · simp [evalSplineK, evalSplineR]
  · have hyU : y ≤ (U : ℝ) := by
      have : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast (le_of_not_ge hUL)
      linarith
    rw [evalSplineK_one]
    simp only [evalSplineR]
    rw [truncPow_eq_zero_of_le 0 L hy, truncPow_eq_zero_of_le 0 U hyU]
    have hloop := evalSpline_splineLoop_of_le val (U - L) L (val L) 0 hy
    rw [evalSplineK_one] at hloop
    rw [hloop]
    ring

theorem evalSpline_spline_zero_of_gt (L U : ℕ) (val : ℕ → ℤ) {y : ℝ} (hy : (U : ℝ) < y) :
    evalSplineK 1 (ChenCoarse.spline L U val) y = 0 := by
  unfold ChenCoarse.spline
  split_ifs with hUL
  · simp [evalSplineK, evalSplineR]
  · have hLU : L < U := lt_of_not_ge hUL
    have hLU_eq : L + (U - L) = U := by omega
    have hyL : (L : ℝ) < y := by
      have : (L : ℝ) < (U : ℝ) := by exact_mod_cast hLU
      linarith
    rw [evalSplineK_one]
    simp only [evalSplineR, truncPow_zero, hyL, hy, ite_true]
    have hy_ge : ((L + (U - L) : ℕ) : ℝ) ≤ y := by rw [hLU_eq]; exact hy.le
    have hloop := evalSpline_splineLoop_of_ge val (U - L) L 0 (y := y) hy_ge
    rw [hLU_eq] at hloop
    rw [evalSplineK_one] at hloop
    rw [hloop]
    push_cast
    ring

theorem evalSpline_spline_chord {L U j : ℕ} (val : ℕ → ℤ)
    (hLj : L ≤ j) (hjU : j < U) {y : ℝ} (hy1 : (j : ℝ) < y) (hy2 : y ≤ ((j + 1 : ℕ) : ℝ)) :
    evalSplineK 1 (ChenCoarse.spline L U val) y =
      (((j + 1 : ℕ) : ℝ) - y) * (val j : ℝ) + (y - (j : ℝ)) * (val (j + 1) : ℝ) := by
  have hLU : ¬ U ≤ L := by omega
  unfold ChenCoarse.spline
  simp only [hLU, ite_false]
  have hyL : (L : ℝ) < y := by
    have : (L : ℝ) ≤ (j : ℝ) := by exact_mod_cast hLj
    linarith
  have hyU : ¬ (U : ℝ) < y := by
    have : ((j + 1 : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ U)
    linarith
  rw [evalSplineK_one]
  simp only [evalSplineR, truncPow_zero, hyL, hyU, ite_true, ite_false]
  have hloop := evalSpline_splineLoop_mid val (U - L) L j 0 hLj (by omega) hy1.le hy2
  rw [evalSplineK_one] at hloop
  rw [hloop]
  push_cast
  ring

theorem exists_knot_of_Ioc {L U : ℕ} {y : ℝ} (h1 : (L : ℝ) < y) (h2 : y ≤ (U : ℝ)) :
    ∃ j : ℕ, L ≤ j ∧ j < U ∧ (j : ℝ) < y ∧ y ≤ ((j + 1 : ℕ) : ℝ) := by
  set c : ℕ := Nat.ceil y
  have hLc : L < c := Nat.lt_ceil.mpr h1
  have hcU : c ≤ U := Nat.ceil_le.mpr h2
  refine ⟨c - 1, by omega, by omega, ?_, ?_⟩
  · by_contra hle
    have hyc : y ≤ ((c - 1 : ℕ) : ℝ) := not_lt.mp hle
    have hcl : c ≤ c - 1 := Nat.ceil_le.mpr hyc
    omega
  · have hsucc : c - 1 + 1 = c := by omega
    rw [hsucc]
    exact Nat.le_ceil y

theorem evalSpline_spline_nonneg (L U : ℕ) (val : ℕ → ℤ)
    (hval : ∀ j, L ≤ j → j ≤ U → 0 ≤ val j) (y : ℝ) :
    0 ≤ evalSplineK 1 (ChenCoarse.spline L U val) y := by
  by_cases hle : y ≤ (L : ℝ)
  · rw [evalSpline_spline_zero_of_le L U val hle]
  by_cases hgt : (U : ℝ) < y
  · rw [evalSpline_spline_zero_of_gt L U val hgt]
  obtain ⟨j, hLj, hjU, hy1, hy2⟩ := exists_knot_of_Ioc (lt_of_not_ge hle) (not_lt.mp hgt)
  rw [evalSpline_spline_chord val hLj hjU hy1 hy2]
  have hv1 : (0 : ℝ) ≤ (val j : ℝ) := by exact_mod_cast hval j hLj (by omega)
  have hv2 : (0 : ℝ) ≤ (val (j + 1) : ℝ) := by exact_mod_cast hval (j + 1) (by omega) (by omega)
  nlinarith

/-! ### 3. Truncated power convolution identity -/

theorem integral_pow_mul_sub_pow (m n : ℕ) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, (t ^ m / (Nat.factorial m : ℝ)) * ((T - t) ^ n / (Nat.factorial n : ℝ)) =
      T ^ (m + n + 1) / (Nat.factorial (m + n + 1) : ℝ) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, add_zero]
    rw [intervalIntegral.integral_div, integral_pow]
    have h0 : (0 : ℝ) ^ (m + 1) = 0 := zero_pow (Nat.succ_ne_zero m)
    rw [h0, sub_zero, div_div, Nat.factorial_succ]
    push_cast
    ring
  | succ n ih =>
    let u : ℝ → ℝ := fun t => (T - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)
    let u' : ℝ → ℝ := fun t => -((T - t) ^ n / (Nat.factorial n : ℝ))
    let v : ℝ → ℝ := fun t => t ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)
    let v' : ℝ → ℝ := fun t => t ^ m / (Nat.factorial m : ℝ)
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt u (u' t) t := by
      intro t _
      have hsub : HasDerivAt (fun x : ℝ => T - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub T
      have hp := (hsub.pow (n + 1)).div_const (Nat.factorial (n + 1) : ℝ)
      convert hp using 1
      dsimp [u']
      rw [Nat.factorial_succ]
      have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hfn, hn1]
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt v (v' t) t := by
      intro t _
      have hp := (hasDerivAt_pow (m + 1) t).div_const (Nat.factorial (m + 1) : ℝ)
      convert hp using 1
      dsimp only [v']
      rw [Nat.factorial_succ]
      have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hfm, hm1]
    have hu' : IntervalIntegrable u' volume 0 T := by
      refine Continuous.intervalIntegrable ?_ 0 T
      dsimp [u']; fun_prop
    have hv' : IntervalIntegrable v' volume 0 T := by
      refine Continuous.intervalIntegrable ?_ 0 T
      dsimp [v']; fun_prop
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have huT : u T = 0 := by dsimp [u]; simp [zero_pow (Nat.succ_ne_zero n)]
    have hv0 : v 0 = 0 := by dsimp [v]; simp [zero_pow (Nat.succ_ne_zero m)]
    rw [huT, hv0, zero_mul, mul_zero, sub_self, zero_sub] at hibp
    have hcomm : ∫ t in (0 : ℝ)..T, v' t * u t = ∫ t in (0 : ℝ)..T, u t * v' t := by
      refine intervalIntegral.integral_congr fun t _ => mul_comm _ _
    have hneg : -(∫ t in (0 : ℝ)..T, u' t * v t) =
        ∫ t in (0 : ℝ)..T, v t * ((T - t) ^ n / (Nat.factorial n : ℝ)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [u', v]; ring
    have hgoal : ∫ t in (0 : ℝ)..T, v' t * u t =
        ∫ t in (0 : ℝ)..T, v t * ((T - t) ^ n / (Nat.factorial n : ℝ)) := by
      rw [hcomm, hibp, hneg]
    dsimp [u, v, v'] at hgoal
    rw [hgoal, ih (m + 1)]
    have heq : m + 1 + n + 1 = m + (n + 1) + 1 := by omega
    rw [heq]

private lemma intervalIntegrable_truncPow_mul (m n a b : ℕ) (y c d : ℝ) :
    IntervalIntegrable (fun u => truncPow m a u * truncPow n b (y - u)) volume c d := by
  refine intervalIntegrable_of_measurable_bdd ?_ ?_
  · exact (measurable_truncPow m a).mul ((measurable_truncPow n b).comp (measurable_const.sub measurable_id))
  · obtain ⟨C1, hC1⟩ := truncPow_bdd m a c d
    obtain ⟨C2, hC2⟩ := truncPow_bdd n b (y - d) (y - c)
    refine ⟨max C1 0 * max C2 0, fun u hu => ?_⟩
    have h1 : |truncPow m a u| ≤ max C1 0 := (hC1 u hu).trans (le_max_left _ _)
    have hyu : y - u ∈ Set.uIcc (y - d) (y - c) := by
      rw [Set.mem_uIcc] at hu ⊢
      rcases hu with ⟨hcd1, hcd2⟩ | ⟨hcd1, hcd2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    have h2 : |truncPow n b (y - u)| ≤ max C2 0 := (hC2 (y - u) hyu).trans (le_max_left _ _)
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)

theorem integral_truncPow_mul_truncPow (m n a b : ℕ) {y : ℝ} (_hy : 0 ≤ y) :
    ∫ u in (0 : ℝ)..y, truncPow m a u * truncPow n b (y - u) =
      truncPow (m + n + 1) (a + b) y := by
  by_cases hle : y ≤ ((a + b : ℕ) : ℝ)
  · rw [truncPow_eq_zero_of_le (m + n + 1) (a + b) hle]
    have hzero : ∫ u in (0 : ℝ)..y, truncPow m a u * truncPow n b (y - u) = ∫ _ in (0 : ℝ)..y, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      by_cases hua : (a : ℝ) < u
      · have hyub : y - u ≤ (b : ℝ) := by push_cast at hle; linarith
        rw [truncPow_eq_zero_of_le n b hyub, mul_zero]
      · rw [truncPow_eq_zero_of_le m a (not_lt.mp hua), zero_mul]
    rw [hzero, intervalIntegral.integral_zero]
  · have hlt : ((a + b : ℕ) : ℝ) < y := lt_of_not_ge hle
    have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hayb : (a : ℝ) < y - (b : ℝ) := by push_cast at hlt; linarith
    have hyby : y - (b : ℝ) ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) b]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_truncPow_mul m n a b y 0 (a : ℝ))
      (intervalIntegrable_truncPow_mul m n a b y (a : ℝ) (y - (b : ℝ)))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_truncPow_mul m n a b y 0 (y - (b : ℝ)))
      (intervalIntegrable_truncPow_mul m n a b y (y - (b : ℝ)) y)
    have hI0a : ∫ u in (0 : ℝ)..(a : ℝ), truncPow m a u * truncPow n b (y - u) = 0 := by
      have hz : ∫ u in (0 : ℝ)..(a : ℝ), truncPow m a u * truncPow n b (y - u) =
          ∫ _ in (0 : ℝ)..(a : ℝ), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ha_nn] at hu
        rw [truncPow_eq_zero_of_le m a hu.2, zero_mul]
      rw [hz, intervalIntegral.integral_zero]
    have hIyby : ∫ u in (y - (b : ℝ))..y, truncPow m a u * truncPow n b (y - u) = 0 := by
      have hz : ∫ u in (y - (b : ℝ))..y, truncPow m a u * truncPow n b (y - u) =
          ∫ _ in (y - (b : ℝ))..y, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hyby] at hu
        rw [truncPow_eq_zero_of_le n b (by linarith [hu.1]), mul_zero]
      rw [hz, intervalIntegral.integral_zero]
    have hmid : ∫ u in (a : ℝ)..(y - (b : ℝ)), truncPow m a u * truncPow n b (y - u) =
        ∫ u in (a : ℝ)..(y - (b : ℝ)),
          ((u - (a : ℝ)) ^ m / (Nat.factorial m : ℝ)) *
          (((y - (b : ℝ)) - u) ^ n / (Nat.factorial n : ℝ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne_ae : ∀ᵐ u ∂volume, u ≠ y - (b : ℝ) := by
        rw [ae_iff]
        simp
      filter_upwards [hne_ae] with u hne hu
      rw [Set.uIoc_of_le hayb.le] at hu
      have hua : (a : ℝ) < u := hu.1
      have hub : (b : ℝ) < y - u := by
        have hlt' : u < y - (b : ℝ) := lt_of_le_of_ne hu.2 hne
        linarith
      unfold truncPow
      simp only [hua, hub, ite_true]
      ring_nf
    have hshift : ∫ u in (a : ℝ)..(y - (b : ℝ)),
          ((u - (a : ℝ)) ^ m / (Nat.factorial m : ℝ)) *
          (((y - (b : ℝ)) - u) ^ n / (Nat.factorial n : ℝ)) =
        ∫ t in (0 : ℝ)..(y - ((a + b : ℕ) : ℝ)),
          (t ^ m / (Nat.factorial m : ℝ)) *
          (((y - ((a + b : ℕ) : ℝ)) - t) ^ n / (Nat.factorial n : ℝ)) := by
      have hs := intervalIntegral.integral_comp_sub_right
        (fun t : ℝ => (t ^ m / (Nat.factorial m : ℝ)) *
          (((y - ((a + b : ℕ) : ℝ)) - t) ^ n / (Nat.factorial n : ℝ)))
        (a : ℝ) (a := (a : ℝ)) (b := y - (b : ℝ))
      rw [sub_self] at hs
      have htop : y - (b : ℝ) - (a : ℝ) = y - ((a + b : ℕ) : ℝ) := by push_cast; ring
      rw [htop] at hs
      rw [← hs]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hsub : y - ((a + b : ℕ) : ℝ) - (u - (a : ℝ)) = y - (b : ℝ) - u := by push_cast; ring
      rw [hsub]
    have htot : ∫ u in (0 : ℝ)..y, truncPow m a u * truncPow n b (y - u) =
        (y - ((a + b : ℕ) : ℝ)) ^ (m + n + 1) / (Nat.factorial (m + n + 1) : ℝ) := by
      rw [← h2, ← h1, hI0a, hIyby, zero_add, add_zero, hmid, hshift, integral_pow_mul_sub_pow]
    rw [htot]
    simp only [truncPow, hlt, ite_true]

theorem measurable_evalSplineK (k : ℕ) (p : ChenCoarse.Spline) :
    Measurable (evalSplineK k p) := by
  induction p with
  | nil =>
    unfold evalSplineK evalSplineR
    exact measurable_const
  | cons t ts ih =>
    unfold evalSplineK evalSplineR
    exact (measurable_const.mul (measurable_truncPow (k + t.1 - 1) t.2.1)).add ih

theorem evalSplineK_bdd (k : ℕ) (p : ChenCoarse.Spline) (c d : ℝ) :
    ∃ C : ℝ, ∀ y ∈ Set.uIcc c d, |evalSplineK k p y| ≤ C := by
  induction p with
  | nil =>
    refine ⟨0, fun _ _ => by simp [evalSplineK, evalSplineR]⟩
  | cons t ts ih =>
    obtain ⟨C1, hC1⟩ := truncPow_bdd (k + t.1 - 1) t.2.1 c d
    obtain ⟨C2, hC2⟩ := ih
    refine ⟨|(t.2.2 : ℝ)| * max C1 0 + max C2 0, fun y hy => ?_⟩
    change |(t.2.2 : ℝ) * truncPow (k + t.1 - 1) t.2.1 y + evalSplineK k ts y| ≤ _
    have h1 := hC1 y hy
    have h2 := hC2 y hy
    have htri := abs_add_le ((t.2.2 : ℝ) * truncPow (k + t.1 - 1) t.2.1 y) (evalSplineK k ts y)
    rw [abs_mul] at htri
    have hm1 : |(t.2.2 : ℝ)| * |truncPow (k + t.1 - 1) t.2.1 y| ≤ |(t.2.2 : ℝ)| * max C1 0 :=
      mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (abs_nonneg _)
    linarith [le_max_left C2 0]

theorem evalSplineK_eq_zero_of_nonpos (k : ℕ) (p : ChenCoarse.Spline) {y : ℝ} (hy : y ≤ 0) :
    evalSplineK k p y = 0 := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalSplineK, evalSplineR]
    unfold evalSplineK at ih
    rw [truncPow_eq_zero_of_nonpos _ _ hy, ih]
    ring

theorem intervalIntegrable_evalSplineK_mul (k1 k2 : ℕ) (p1 p2 : ChenCoarse.Spline)
    (y c d : ℝ) :
    IntervalIntegrable (fun u => evalSplineK k1 p1 u * evalSplineK k2 p2 (y - u)) volume c d := by
  refine intervalIntegrable_of_measurable_bdd ?_ ?_
  · exact (measurable_evalSplineK k1 p1).mul
      ((measurable_evalSplineK k2 p2).comp (measurable_const.sub measurable_id))
  · obtain ⟨C1, hC1⟩ := evalSplineK_bdd k1 p1 c d
    obtain ⟨C2, hC2⟩ := evalSplineK_bdd k2 p2 (y - d) (y - c)
    refine ⟨max C1 0 * max C2 0, fun u hu => ?_⟩
    have hyu : y - u ∈ Set.uIcc (y - d) (y - c) := by
      rw [Set.mem_uIcc] at hu ⊢
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    rw [abs_mul]
    exact mul_le_mul ((hC1 u hu).trans (le_max_left _ _))
      ((hC2 (y - u) hyu).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)

theorem evalSplineK_convList {k A B : ℕ} (hk : 1 ≤ k) (hB : 0 < B)
    (p sl : ChenCoarse.Spline) {y : ℝ} (hy0 : 0 ≤ y) (hyAB : y ≤ (A : ℝ) / (B : ℝ)) :
    evalSplineK (k + 1) (ChenCoarse.convList p sl A B) y =
      ∫ u in (0 : ℝ)..y, evalSplineK 1 sl u * evalSplineK k p (y - u) := by
  unfold evalSplineK
  rw [evalSplineR_convList]
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hdrop : ∀ (e a i j : ℕ),
      (if B * (j + a) < A then truncPow (k + 1 + (i + e) - 1) (j + a) y else 0) =
      truncPow (e + (k + i - 1) + 1) (a + j) y := by
    intro e a i j
    have hexp : k + 1 + (i + e) - 1 = e + (k + i - 1) + 1 := by omega
    have hadd : j + a = a + j := by omega
    rw [hexp, hadd]
    split_ifs with hlt
    · rfl
    · have hge : (A : ℝ) / (B : ℝ) ≤ ((a + j : ℕ) : ℝ) := by
        rw [div_le_iff₀ hBR]
        have hnat : A ≤ B * (a + j) := not_lt.mp hlt
        have hR : (A : ℝ) ≤ (B : ℝ) * ((a + j : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      exact (truncPow_eq_zero_of_le _ _ (hyAB.trans hge)).symm
  have hfn_eq : (fun e a => evalSplineR (fun i j =>
        if B * (j + a) < A then truncPow (k + 1 + (i + e) - 1) (j + a) y else 0) p) =
      (fun e a => evalSplineR (fun i j => truncPow (e + (k + i - 1) + 1) (a + j) y) p) := by
    funext e a; congr 1; funext i j; exact hdrop e a i j
  rw [hfn_eq]
  induction sl with
  | nil =>
    simp [evalSplineR]
  | cons s ss ihs =>
    simp only [evalSplineR]
    have hsplit : ∫ u in (0 : ℝ)..y,
          ((s.2.2 : ℝ) * truncPow (1 + s.1 - 1) s.2.1 u +
            evalSplineR (fun i j => truncPow (1 + i - 1) j u) ss) *
          evalSplineR (fun i j => truncPow (k + i - 1) j (y - u)) p =
        (s.2.2 : ℝ) * (∫ u in (0 : ℝ)..y,
          truncPow s.1 s.2.1 u * evalSplineR (fun i j => truncPow (k + i - 1) j (y - u)) p) +
        ∫ u in (0 : ℝ)..y,
          evalSplineR (fun i j => truncPow (1 + i - 1) j u) ss *
          evalSplineR (fun i j => truncPow (k + i - 1) j (y - u)) p := by
      have hi1 : IntervalIntegrable (fun u => (s.2.2 : ℝ) *
          (truncPow s.1 s.2.1 u * evalSplineK k p (y - u))) volume 0 y :=
        (intervalIntegrable_eq
          (intervalIntegrable_evalSplineK_mul 1 k [(s.1, s.2.1, 1)] p y 0 y)
          (fun u => by simp [evalSplineK, evalSplineR])).const_mul (s.2.2 : ℝ)
      have hi2 : IntervalIntegrable (fun u => evalSplineK 1 ss u * evalSplineK k p (y - u)) volume 0 y :=
        intervalIntegrable_evalSplineK_mul 1 k ss p y 0 y
      have hcongr : ∫ u in (0 : ℝ)..y,
            ((s.2.2 : ℝ) * truncPow (1 + s.1 - 1) s.2.1 u +
              evalSplineR (fun i j => truncPow (1 + i - 1) j u) ss) *
            evalSplineR (fun i j => truncPow (k + i - 1) j (y - u)) p =
          ∫ u in (0 : ℝ)..y,
            ((s.2.2 : ℝ) * (truncPow s.1 s.2.1 u * evalSplineK k p (y - u)) +
             evalSplineK 1 ss u * evalSplineK k p (y - u)) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        unfold evalSplineK
        simp only [Nat.add_sub_cancel_left]
        ring
      rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
      rfl
    rw [hsplit, ihs]
    congr 1; congr 1
    clear ihs hsplit hfn_eq hdrop
    induction p with
    | nil => simp [evalSplineR]
    | cons t ts iht =>
      simp only [evalSplineR]
      have hi1 : IntervalIntegrable (fun u => (t.2.2 : ℝ) *
          (truncPow s.1 s.2.1 u * truncPow (k + t.1 - 1) t.2.1 (y - u))) volume 0 y :=
        (intervalIntegrable_truncPow_mul s.1 (k + t.1 - 1) s.2.1 t.2.1 y 0 y).const_mul (t.2.2 : ℝ)
      have hi2 : IntervalIntegrable (fun u =>
          truncPow s.1 s.2.1 u * evalSplineK k ts (y - u)) volume 0 y :=
        intervalIntegrable_eq
          (intervalIntegrable_evalSplineK_mul 1 k [(s.1, s.2.1, 1)] ts y 0 y)
          (fun u => by simp [evalSplineK, evalSplineR])
      have hcongr : ∫ u in (0 : ℝ)..y, truncPow s.1 s.2.1 u *
            ((t.2.2 : ℝ) * truncPow (k + t.1 - 1) t.2.1 (y - u) +
              evalSplineR (fun i j => truncPow (k + i - 1) j (y - u)) ts) =
          ∫ u in (0 : ℝ)..y,
            ((t.2.2 : ℝ) * (truncPow s.1 s.2.1 u * truncPow (k + t.1 - 1) t.2.1 (y - u)) +
              truncPow s.1 s.2.1 u * evalSplineK k ts (y - u)) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        unfold evalSplineK; ring
      rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
          integral_truncPow_mul_truncPow s.1 (k + t.1 - 1) s.2.1 t.2.1 hy0]
      unfold evalSplineK
      rw [iht]

theorem evalSplineK_convList_spline {k A B L U : ℕ} (hk : 1 ≤ k) (hB : 0 < B) (hLU : L < U)
    (p : ChenCoarse.Spline) (val : ℕ → ℤ) {y : ℝ} (hy0 : 0 ≤ y) (hyAB : y ≤ (A : ℝ) / (B : ℝ)) :
    evalSplineK (k + 1) (ChenCoarse.convList p (ChenCoarse.spline L U val) A B) y =
      ∫ u in (L : ℝ)..(U : ℝ),
        evalSplineK 1 (ChenCoarse.spline L U val) u * evalSplineK k p (y - u) := by
  rw [evalSplineK_convList hk hB p (ChenCoarse.spline L U val) hy0 hyAB]
  set g : ℝ → ℝ := fun u => evalSplineK 1 (ChenCoarse.spline L U val) u * evalSplineK k p (y - u)
  have hg_int : ∀ c d : ℝ, IntervalIntegrable g volume c d := fun c d =>
    intervalIntegrable_evalSplineK_mul 1 k (ChenCoarse.spline L U val) p y c d
  have hzero_le_L : ∀ {c d : ℝ}, c ≤ d → d ≤ (L : ℝ) → ∫ u in c..d, g u = 0 := by
    intro c d hcd hdL
    have hz : ∫ u in c..d, g u = ∫ _ in c..d, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hcd] at hu
      dsimp [g]
      rw [evalSpline_spline_zero_of_le L U val (hu.2.trans hdL), zero_mul]
    rw [hz, intervalIntegral.integral_zero]
  have hzero_ge_U : ∀ {c d : ℝ}, (U : ℝ) ≤ c → c ≤ d → ∫ u in c..d, g u = 0 := by
    intro c d hUc hcd
    have hz : ∫ u in c..d, g u = ∫ _ in c..d, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [Set.uIoc_of_le hcd] at hu
      dsimp [g]
      rw [evalSpline_spline_zero_of_gt L U val (hUc.trans_lt hu.1), zero_mul]
    rw [hz, intervalIntegral.integral_zero]
  have hzero_ge_y : ∀ {c d : ℝ}, y ≤ c → c ≤ d → ∫ u in c..d, g u = 0 := by
    intro c d hyc hcd
    have hz : ∫ u in c..d, g u = ∫ _ in c..d, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hcd] at hu
      dsimp [g]
      rw [evalSplineK_eq_zero_of_nonpos k p (by linarith [hu.1]), mul_zero]
    rw [hz, intervalIntegral.integral_zero]
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hLU_R : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hLU.le
  rcases le_or_gt y (L : ℝ) with hyL | hLy
  · rw [hzero_le_L hy0 hyL, hzero_ge_y hyL hLU_R]
  · rcases le_or_gt y (U : ℝ) with hyU | hUy
    · have h1 := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (L : ℝ)) (hg_int (L : ℝ) y)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hg_int (L : ℝ) y) (hg_int y (U : ℝ))
      rw [hzero_le_L hL_nn le_rfl, zero_add] at h1
      rw [hzero_ge_y le_rfl hyU, add_zero] at h2
      linarith
    · have h1 := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (L : ℝ)) (hg_int (L : ℝ) (U : ℝ))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (U : ℝ)) (hg_int (U : ℝ) y)
      rw [hzero_le_L hL_nn le_rfl, zero_add] at h1
      rw [hzero_ge_U le_rfl hUy.le, add_zero] at h2
      linarith

theorem evalSplineK_convList_recip {k A B h i : ℕ} (hk : 1 ≤ k) (hB : 0 < B)
    (hLU : ChenCoarse.cutAt i / h < ChenCoarse.cutAt (i + 1) / h)
    (lower : Bool) (p : ChenCoarse.Spline) {y : ℝ} (hy0 : 0 ≤ y) (hyAB : y ≤ (A : ℝ) / (B : ℝ)) :
    evalSplineK (k + 1) (ChenCoarse.convList p (ChenCoarse.recip h i lower) A B) y =
      ∫ u in ((ChenCoarse.cutAt i / h : ℕ) : ℝ)..((ChenCoarse.cutAt (i + 1) / h : ℕ) : ℝ),
        evalSplineK 1 (ChenCoarse.recip h i lower) u * evalSplineK k p (y - u) := by
  unfold ChenCoarse.recip
  exact evalSplineK_convList_spline hk hB hLU p _ hy0 hyAB

theorem evalSplineK_convList_initPoly {A B : ℕ} (hB : 0 < B) (sl : ChenCoarse.Spline)
    {y : ℝ} (hyAB : y ≤ (A : ℝ) / (B : ℝ)) :
    evalSplineK 1 (ChenCoarse.convList ChenCoarse.initPoly sl A B) y =
      evalSplineK 1 sl y := by
  unfold evalSplineK
  rw [evalSplineR_convList]
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  refine evalSplineR_congr fun t _ => ?_
  simp only [ChenCoarse.initPoly, evalSplineR, Int.cast_one, one_mul, add_zero, zero_add]
  split_ifs with hlt
  · rfl
  · have hge : (A : ℝ) / (B : ℝ) ≤ (t.2.1 : ℝ) := by
      rw [div_le_iff₀ hBR]
      have hR : (A : ℝ) ≤ (B : ℝ) * (t.2.1 : ℝ) := by exact_mod_cast (not_lt.mp hlt)
      linarith
    exact (truncPow_eq_zero_of_le _ _ (hyAB.trans hge)).symm

/-! ### 4. Pointwise reciprocal and kernel spline bounds -/

private lemma inv_chord_identity {j : ℕ} (hj : 0 < j) {y : ℝ} (hy : 0 < y) :
    (((j + 1 : ℕ) : ℝ) - y) * (1 / (j : ℝ)) + (y - (j : ℝ)) * (1 / ((j + 1 : ℕ) : ℝ)) - 1 / y =
      (y - (j : ℝ)) * (((j + 1 : ℕ) : ℝ) - y) / (y * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hj1R : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  push_cast
  field_simp [hjR.ne', hj1R.ne', hy.ne']
  ring

theorem recip_nonneg (h i : ℕ) (lower : Bool) (y : ℝ) :
    0 ≤ evalSplineK 1 (ChenCoarse.recip h i lower) y / (ChenCoarse.precision : ℝ) := by
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  refine div_nonneg ?_ hP.le
  unfold ChenCoarse.recip
  refine evalSpline_spline_nonneg _ _ _ (fun j _ _ => ?_) y
  cases lower
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hj : j = 0
    · subst hj; unfold ChenCoarse.ceilQ; simp
    · have hcl := CoarseAnalyticAux.div_le_ceilQ (Int.ofNat ChenCoarse.precision) (Nat.pos_of_ne_zero hj)
      have hnn : (0 : ℝ) ≤ ((Int.ofNat ChenCoarse.precision : ℤ) : ℝ) / (j : ℝ) := by
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
        positivity
      have h0 : (0 : ℝ) ≤ (ChenCoarse.ceilQ (Int.ofNat ChenCoarse.precision) j : ℝ) :=
        le_trans hnn hcl
      exact_mod_cast h0
  · simp only [ite_true]
    exact Int.natCast_nonneg _

theorem recip_lower_le {h i : ℕ} (hL : 0 < ChenCoarse.cutAt i / h)
    {y : ℝ} (hy1 : ((ChenCoarse.cutAt i / h : ℕ) : ℝ) < y)
    (hy2 : y ≤ ((ChenCoarse.cutAt (i + 1) / h : ℕ) : ℝ)) :
    evalSplineK 1 (ChenCoarse.recip h i true) y / (ChenCoarse.precision : ℝ) ≤ 1 / y := by
  set L : ℕ := ChenCoarse.cutAt i / h
  set U : ℕ := ChenCoarse.cutAt (i + 1) / h
  set R : ℕ := 4 * L * (L + 1)
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  obtain ⟨j, hLj, hjU, hyj1, hyj2⟩ := exists_knot_of_Ioc hy1 hy2
  have hj_pos : 0 < j := lt_of_lt_of_le hL hLj
  have hy_pos : 0 < y := lt_trans (by positivity) hy1
  unfold ChenCoarse.recip
  change evalSplineK 1 (ChenCoarse.spline L U
    (fun k => Int.ofNat (ChenCoarse.precision * R / (k * (R + 1))))) y /
      (ChenCoarse.precision : ℝ) ≤ 1 / y
  rw [evalSpline_spline_chord _ hLj hjU hyj1 hyj2]
  have hknot : ∀ k : ℕ, 0 < k →
      ((Int.ofNat (ChenCoarse.precision * R / (k * (R + 1))) : ℤ) : ℝ) /
        (ChenCoarse.precision : ℝ) ≤ (R : ℝ) / ((R : ℝ) + 1) * (1 / (k : ℝ)) := by
    intro k hk
    have hden_pos : 0 < k * (R + 1) := by positivity
    have hnat : ChenCoarse.precision * R / (k * (R + 1)) * (k * (R + 1)) ≤
        ChenCoarse.precision * R := Nat.div_mul_le_self _ _
    have hR_le : ((ChenCoarse.precision * R / (k * (R + 1)) : ℕ) : ℝ) *
        ((k * (R + 1) : ℕ) : ℝ) ≤ ((ChenCoarse.precision * R : ℕ) : ℝ) := by exact_mod_cast hnat
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    push_cast at hR_le ⊢
    rw [div_le_iff₀ hP]
    have hmul : ((ChenCoarse.precision * R / (k * (R + 1)) : ℕ) : ℝ) * ((k : ℝ) * ((R : ℝ) + 1)) ≤
        (ChenCoarse.precision : ℝ) * (R : ℝ) := by linarith
    have hdiv : ((ChenCoarse.precision * R / (k * (R + 1)) : ℕ) : ℝ) ≤
        (ChenCoarse.precision : ℝ) * (R : ℝ) / ((k : ℝ) * ((R : ℝ) + 1)) :=
      (le_div_iff₀ (mul_pos hkR hR1)).mpr hmul
    calc ((ChenCoarse.precision * R / (k * (R + 1)) : ℕ) : ℝ)
        ≤ (ChenCoarse.precision : ℝ) * (R : ℝ) / ((k : ℝ) * ((R : ℝ) + 1)) := hdiv
      _ = (R : ℝ) / ((R : ℝ) + 1) * (1 / (k : ℝ)) * (ChenCoarse.precision : ℝ) := by
          field_simp [hkR.ne', hR1.ne']
  have hk1 := hknot j hj_pos
  have hk2 := hknot (j + 1) (Nat.succ_pos j)
  have hchord_id := inv_chord_identity hj_pos hy_pos
  have hbubble : (y - (j : ℝ)) * (((j + 1 : ℕ) : ℝ) - y) ≤ 1 / 4 := by
    have h1 := CoarseAnalyticAux.mul_sub_le_sq_div_four (a := (j : ℝ)) (b := ((j + 1 : ℕ) : ℝ)) (x := y)
    have hdiff : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
    rw [hdiff] at h1
    linarith
  have hjL : (L : ℝ) * ((L : ℝ) + 1) ≤ (j : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    have h1 : (L : ℝ) ≤ (j : ℝ) := by exact_mod_cast hLj
    push_cast; nlinarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by dsimp [R]; positivity
  have hR_eq : (R : ℝ) = 4 * (L : ℝ) * ((L : ℝ) + 1) := by dsimp [R]; push_cast; ring
  have hrel : (y - (j : ℝ)) * (((j + 1 : ℕ) : ℝ) - y) / (y * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) ≤
      (1 / y) * (1 / (R : ℝ)) := by
    have hden_le : y * (R : ℝ) ≤ 4 * (y * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
      rw [hR_eq]; nlinarith
    have hden_pos : 0 < y * (j : ℝ) * ((j + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hden_pos]
    have h1 : (y - (j : ℝ)) * (((j + 1 : ℕ) : ℝ) - y) ≤ 1 / 4 := hbubble
    have h2 : (1 / y) * (1 / (R : ℝ)) * (y * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) =
        (j : ℝ) * ((j + 1 : ℕ) : ℝ) / (R : ℝ) := by field_simp [hy_pos.ne', hR_pos.ne']
    rw [h2, le_div_iff₀ hR_pos, hR_eq]
    nlinarith
  have hchord_up :
      (((j + 1 : ℕ) : ℝ) - y) * (1 / (j : ℝ)) + (y - (j : ℝ)) * (1 / ((j + 1 : ℕ) : ℝ)) ≤
      (1 / y) * (((R : ℝ) + 1) / (R : ℝ)) := by
    have hsum : (1 / y) + (1 / y) * (1 / (R : ℝ)) = (1 / y) * (((R : ℝ) + 1) / (R : ℝ)) := by
      field_simp [hy_pos.ne', hR_pos.ne']
    linarith
  have hscale : (R : ℝ) / ((R : ℝ) + 1) *
      ((((j + 1 : ℕ) : ℝ) - y) * (1 / (j : ℝ)) + (y - (j : ℝ)) * (1 / ((j + 1 : ℕ) : ℝ))) ≤ 1 / y := by
    have h1 := mul_le_mul_of_nonneg_left hchord_up (by positivity : (0 : ℝ) ≤ (R : ℝ) / ((R : ℝ) + 1))
    have h2 : (R : ℝ) / ((R : ℝ) + 1) * ((1 / y) * (((R : ℝ) + 1) / (R : ℝ))) = 1 / y := by
      field_simp [hR_pos.ne', (by positivity : (R : ℝ) + 1 ≠ 0)]
    linarith
  have hw1 : 0 ≤ ((j + 1 : ℕ) : ℝ) - y := by linarith
  have hw2 : 0 ≤ y - (j : ℝ) := by linarith
  rw [add_div, mul_div_assoc, mul_div_assoc]
  have hm1 := mul_le_mul_of_nonneg_left hk1 hw1
  have hm2 := mul_le_mul_of_nonneg_left hk2 hw2
  linarith

theorem recip_upper_ge {h i : ℕ} (hL : 0 < ChenCoarse.cutAt i / h)
    {y : ℝ} (hy1 : ((ChenCoarse.cutAt i / h : ℕ) : ℝ) < y)
    (hy2 : y ≤ ((ChenCoarse.cutAt (i + 1) / h : ℕ) : ℝ)) :
    1 / y ≤ evalSplineK 1 (ChenCoarse.recip h i false) y / (ChenCoarse.precision : ℝ) := by
  set L : ℕ := ChenCoarse.cutAt i / h
  set U : ℕ := ChenCoarse.cutAt (i + 1) / h
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  obtain ⟨j, hLj, hjU, hyj1, hyj2⟩ := exists_knot_of_Ioc hy1 hy2
  have hj_pos : 0 < j := lt_of_lt_of_le hL hLj
  have hy_pos : 0 < y := lt_trans (by positivity) hy1
  unfold ChenCoarse.recip
  change 1 / y ≤ evalSplineK 1 (ChenCoarse.spline L U
    (fun k => ChenCoarse.ceilQ (Int.ofNat ChenCoarse.precision) k)) y /
      (ChenCoarse.precision : ℝ)
  rw [evalSpline_spline_chord _ hLj hjU hyj1 hyj2, add_div, mul_div_assoc, mul_div_assoc]
  have hknot : ∀ k : ℕ, 0 < k →
      1 / (k : ℝ) ≤ (ChenCoarse.ceilQ (Int.ofNat ChenCoarse.precision) k : ℝ) /
        (ChenCoarse.precision : ℝ) := by
    intro k hk
    have hcl := CoarseAnalyticAux.div_le_ceilQ (Int.ofNat ChenCoarse.precision) hk
    have hdiv := div_le_div_of_nonneg_right hcl hP.le
    have hsimp : ((Int.ofNat ChenCoarse.precision : ℤ) : ℝ) / (k : ℝ) / (ChenCoarse.precision : ℝ) =
        1 / (k : ℝ) := by
      have hkR : (k : ℝ) ≠ 0 := by positivity
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      field_simp [hP.ne', hkR]
    linarith
  have hk1 := hknot j hj_pos
  have hk2 := hknot (j + 1) (Nat.succ_pos j)
  have hchord_id := inv_chord_identity hj_pos hy_pos
  have hnn : 0 ≤ (y - (j : ℝ)) * (((j + 1 : ℕ) : ℝ) - y) / (y * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
    have h1 : 0 ≤ y - (j : ℝ) := by linarith
    have h2 : 0 ≤ ((j + 1 : ℕ) : ℝ) - y := by linarith
    positivity
  have hm1 := mul_le_mul_of_nonneg_left hk1 (by linarith : 0 ≤ ((j + 1 : ℕ) : ℝ) - y)
  have hm2 := mul_le_mul_of_nonneg_left hk2 (by linarith : 0 ≤ y - (j : ℝ))
  linarith

/-- Per-row uniform kernel chord interpolation error unit `4 / (0.063 * 40000 * 8 * 21^2)`. -/
noncomputable def directErrUnit : ℝ :=
  (4 / (63 / 1000 : ℝ)) / (40000 * 8 * 21 ^ 2 : ℝ)

theorem thirtyfive_mul_directErrUnit : 35 * directErrUnit = 1 / 63504 := by
  unfold directErrUnit
  norm_num

private lemma kernel_params {q : ℕ} (hq : q = 0 ∨ q = 1) :
    let b := ChenCoarse.cutAt q / 3
    21 ≤ b ∧ 3 * b = ChenCoarse.cutAt q ∧ b * (189 / b) = 189 ∧
    157 * (189 / b) ≤ 1512 ∧ 157 + 1 ≤ 8 * b ∧ 1 ≤ max 1 (b / 2) ∧
    (63 / 1000 : ℝ) ≤ ChenCore.cutR q ∧
    ((mkRat (ChenCoarse.cutAt q : ℤ) 1000 : ℚ) : ℝ) = ChenCore.cutR q := by
  rcases hq with rfl | rfl
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · unfold ChenCore.cutR ChenCore.cutRat ChenCore.cutsNat; norm_num
    · unfold ChenCoarse.cutAt ChenCoarse.cuts ChenCore.cutR ChenCore.cutRat ChenCore.cutsNat
      rw [Rat.mkRat_eq_div]; norm_num
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · unfold ChenCore.cutR ChenCore.cutRat ChenCore.cutsNat; norm_num
    · unfold ChenCoarse.cutAt ChenCoarse.cuts ChenCore.cutR ChenCore.cutRat ChenCore.cutsNat
      rw [Rat.mkRat_eq_div]; norm_num

theorem kernel_lower_le {q : ℕ} (hq : q = 0 ∨ q = 1) {y : ℝ}
    (hy1 : ((max 1 (ChenCoarse.cutAt q / 3 / 2) : ℕ) : ℝ) < y) (hy2 : y ≤ 157) :
    evalSplineK 1 (ChenCoarse.kernel q true) y / (ChenCoarse.precision : ℝ) ≤
      BjsBridge.directKernel q true ((3 / 1000 : ℝ) * y) + directErrUnit := by
  have hp := kernel_params hq
  dsimp only at hp
  set b : ℕ := ChenCoarse.cutAt q / 3
  set L : ℕ := max 1 (b / 2)
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have ht_pos : (0 : ℝ) < ChenCore.cutR q := lt_of_lt_of_le (by norm_num) hp.2.2.2.2.2.2.1
  obtain ⟨j, hLj, hjU, hyj1, hyj2⟩ := exists_knot_of_Ioc (U := 157) hy1 (by norm_num; exact hy2)
  have hj1 : 1 ≤ j := le_trans hp.2.2.2.2.2.1 hLj
  unfold ChenCoarse.kernel
  change evalSplineK 1 (ChenCoarse.spline L 157 _) y / (ChenCoarse.precision : ℝ) ≤ _
  rw [evalSpline_spline_chord _ hLj hjU hyj1 hyj2, add_div, mul_div_assoc, mul_div_assoc]
  simp only [ite_true]
  have hknot : ∀ k : ℕ, 1 ≤ k → k ≤ 157 →
      (((4 * ((ChenCoarse.raw (k * (189 / b))).fl : ℚ) /
          (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b)).floor : ℤ) : ℝ) /
        (ChenCoarse.precision : ℝ) ≤
      (4 / ChenCore.cutR q) * CoarseAnalyticAux.normf ((k : ℝ) / (b : ℝ)) := by
    intro k hk1 hk157
    have hfl_rat : (((4 * ((ChenCoarse.raw (k * (189 / b))).fl : ℚ) /
          (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b)).floor : ℤ) : ℝ) ≤
        ((4 * ((ChenCoarse.raw (k * (189 / b))).fl : ℚ) /
          (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b) : ℚ) : ℝ) := by
      exact_mod_cast Rat.floor_le (4 * ((ChenCoarse.raw (k * (189 / b))).fl : ℚ) /
        (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b))
    have hcast : ((4 * ((ChenCoarse.raw (k * (189 / b))).fl : ℚ) /
          (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b) : ℚ) : ℝ) /
        (ChenCoarse.precision : ℝ) =
        (4 / ChenCore.cutR q) *
          ((((ChenCoarse.raw (k * (189 / b))).fl : ℝ) / (ChenCoarse.precision : ℝ)) /
            ((k : ℝ) / (b : ℝ))) := by
      simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, hp.2.2.2.2.2.2.2]
      rw [Rat.mkRat_eq_div]
      push_cast
      have hkR : (k : ℝ) ≠ 0 := by positivity
      field_simp [hP.ne', ht_pos.ne', hb_pos.ne', hkR]
    have h189_pos : 1 ≤ 189 / b := by
      have : b * (189 / b) = 189 := hp.2.2.1
      nlinarith
    have hidx1 : 1 ≤ k * (189 / b) := Nat.mul_pos hk1 h189_pos
    have hidx2 : k * (189 / b) ≤ 1512 :=
      (Nat.mul_le_mul_right (189 / b) hk157).trans hp.2.2.2.1
    have hmesh := (CoarseAnalyticAux.mesh_enclosure (k * (189 / b)) hidx1 hidx2).1
    have harg : ((k * (189 / b) : ℕ) : ℝ) / 189 = (k : ℝ) / (b : ℝ) := by
      have hmul : (b : ℝ) * ((189 / b : ℕ) : ℝ) = 189 := by exact_mod_cast hp.2.2.1
      push_cast
      field_simp [hb_pos.ne']
      linarith
    rw [harg] at hmesh
    have hdiv_le := div_le_div_of_nonneg_right hfl_rat hP.le
    rw [hcast] at hdiv_le
    have hkb_pos : (0 : ℝ) < (k : ℝ) / (b : ℝ) := by positivity
    have hnorm : (((ChenCoarse.raw (k * (189 / b))).fl : ℝ) / (ChenCoarse.precision : ℝ)) /
        ((k : ℝ) / (b : ℝ)) ≤ CoarseAnalyticAux.normf ((k : ℝ) / (b : ℝ)) :=
      div_le_div_of_nonneg_right hmesh hkb_pos.le
    exact hdiv_le.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have h8b : 157 + 1 ≤ 8 * b := hp.2.2.2.2.1
  have hk1 := hknot j hj1 (by omega)
  have hk2 := hknot (j + 1) (by omega) (by omega)
  have hs1 : (j : ℝ) / (b : ℝ) ≤ y / (b : ℝ) := div_le_div_of_nonneg_right hyj1.le hb_pos.le
  have hs2 : y / (b : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (b : ℝ) := div_le_div_of_nonneg_right hyj2 hb_pos.le
  have hchord := CoarseAnalyticAux.normf_coarse_chord_lower hp.1 hj1 (by omega) hs1 hs2
  have hchord_eq : CoarseAnalyticAux.chord CoarseAnalyticAux.normf
        ((j : ℝ) / (b : ℝ)) (((j + 1 : ℕ) : ℝ) / (b : ℝ)) (y / (b : ℝ)) =
      (((j + 1 : ℕ) : ℝ) - y) * CoarseAnalyticAux.normf ((j : ℝ) / (b : ℝ)) +
      (y - (j : ℝ)) * CoarseAnalyticAux.normf (((j + 1 : ℕ) : ℝ) / (b : ℝ)) := by
    have hne : (j : ℝ) / (b : ℝ) ≠ ((j + 1 : ℕ) : ℝ) / (b : ℝ) := by
      push_cast; intro heq
      have h1 := (div_left_inj₀ hb_pos.ne').mp heq
      linarith
    rw [CoarseAnalyticAux.chord_eq_convex _ hne]
    push_cast
    field_simp [hb_pos.ne']
    ring
  have hker_eq : (4 / ChenCore.cutR q) * CoarseAnalyticAux.normf (y / (b : ℝ)) =
      BjsBridge.directKernel q true ((3 / 1000 : ℝ) * y) := by
    unfold CoarseAnalyticAux.normf BjsBridge.directKernel
    simp only [ite_true]
    have h3b : ChenCore.cutR q = 3 * (b : ℝ) / 1000 := by
      rw [← hp.2.2.2.2.2.2.2, Rat.mkRat_eq_div]
      have h3bN : (ChenCoarse.cutAt q : ℝ) = 3 * (b : ℝ) := by exact_mod_cast hp.2.1.symm
      push_cast; rw [h3bN]
    have hy_pos : 0 < y := lt_trans (by positivity) hy1
    have harg : (3 / 1000 : ℝ) * y / ChenCore.cutR q = y / (b : ℝ) := by
      rw [h3b]; field_simp [hb_pos.ne']
    rw [harg, h3b]
    field_simp [hb_pos.ne', hy_pos.ne']
  have herr : (4 / ChenCore.cutR q) * (1 / (40000 * 8 * 21 ^ 2 : ℝ)) ≤ directErrUnit := by
    unfold directErrUnit
    have hdiv : 4 / ChenCore.cutR q ≤ 4 / (63 / 1000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp.2.2.2.2.2.2.1
    calc (4 / ChenCore.cutR q) * (1 / (40000 * 8 * 21 ^ 2 : ℝ))
        ≤ (4 / (63 / 1000 : ℝ)) * (1 / (40000 * 8 * 21 ^ 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (4 / (63 / 1000 : ℝ)) / (40000 * 8 * 21 ^ 2 : ℝ) := by ring
  have hm1 := mul_le_mul_of_nonneg_left hk1 (by linarith : 0 ≤ ((j + 1 : ℕ) : ℝ) - y)
  have hm2 := mul_le_mul_of_nonneg_left hk2 (by linarith : 0 ≤ y - (j : ℝ))
  have hmul_chord := mul_le_mul_of_nonneg_left hchord (by positivity : 0 ≤ 4 / ChenCore.cutR q)
  rw [hchord_eq] at hmul_chord
  linarith

theorem kernel_upper_ge {q : ℕ} (hq : q = 0 ∨ q = 1) {y : ℝ}
    (hy1 : ((max 1 (ChenCoarse.cutAt q / 3 / 2) : ℕ) : ℝ) < y) (hy2 : y ≤ 157) :
    BjsBridge.directKernel q false ((3 / 1000 : ℝ) * y) ≤
      evalSplineK 1 (ChenCoarse.kernel q false) y / (ChenCoarse.precision : ℝ) + directErrUnit := by
  have hp := kernel_params hq
  dsimp only at hp
  set b : ℕ := ChenCoarse.cutAt q / 3
  set L : ℕ := max 1 (b / 2)
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have ht_pos : (0 : ℝ) < ChenCore.cutR q := lt_of_lt_of_le (by norm_num) hp.2.2.2.2.2.2.1
  obtain ⟨j, hLj, hjU, hyj1, hyj2⟩ := exists_knot_of_Ioc (U := 157) hy1 (by norm_num; exact hy2)
  have hj1 : 1 ≤ j := le_trans hp.2.2.2.2.2.1 hLj
  unfold ChenCoarse.kernel
  change _ ≤ evalSplineK 1 (ChenCoarse.spline L 157 _) y / (ChenCoarse.precision : ℝ) + directErrUnit
  rw [evalSpline_spline_chord _ hLj hjU hyj1 hyj2, add_div, mul_div_assoc, mul_div_assoc]
  simp only [Bool.false_eq_true, ite_false]
  have hknot : ∀ k : ℕ, 1 ≤ k → k ≤ 157 →
      (4 / ChenCore.cutR q) * CoarseAnalyticAux.normF ((k : ℝ) / (b : ℝ)) ≤
      (((4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
          (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b)).ceil : ℤ) : ℝ) /
        (ChenCoarse.precision : ℝ) := by
    intro k hk1 hk157
    have hcl_rat : ((4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
          (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b) : ℚ) : ℝ) ≤
        (((4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
          (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b)).ceil : ℤ) : ℝ) := by
      exact_mod_cast Rat.le_ceil (x := 4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
        (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b))
    have hcast : ((4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
          (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b) : ℚ) : ℝ) /
        (ChenCoarse.precision : ℝ) =
        (4 / ChenCore.cutR q) *
          ((((ChenCoarse.raw (k * (189 / b))).Fu : ℝ) / (ChenCoarse.precision : ℝ)) /
            ((k : ℝ) / (b : ℝ))) := by
      simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, hp.2.2.2.2.2.2.2]
      rw [Rat.mkRat_eq_div]
      push_cast
      have hkR : (k : ℝ) ≠ 0 := by positivity
      field_simp [hP.ne', ht_pos.ne', hb_pos.ne', hkR]
    have h189_pos : 1 ≤ 189 / b := by
      have : b * (189 / b) = 189 := hp.2.2.1
      nlinarith
    have hidx1 : 1 ≤ k * (189 / b) := Nat.mul_pos hk1 h189_pos
    have hidx2 : k * (189 / b) ≤ 1512 :=
      (Nat.mul_le_mul_right (189 / b) hk157).trans hp.2.2.2.1
    have hmesh := (CoarseAnalyticAux.mesh_enclosure (k * (189 / b)) hidx1 hidx2).2.2.2
    have harg : ((k * (189 / b) : ℕ) : ℝ) / 189 = (k : ℝ) / (b : ℝ) := by
      have hmul : (b : ℝ) * ((189 / b : ℕ) : ℝ) = 189 := by exact_mod_cast hp.2.2.1
      push_cast
      field_simp [hb_pos.ne']
      linarith
    rw [harg] at hmesh
    have hdiv_le := div_le_div_of_nonneg_right hcl_rat hP.le
    rw [hcast] at hdiv_le
    have hkb_pos : (0 : ℝ) < (k : ℝ) / (b : ℝ) := by positivity
    have hnorm : CoarseAnalyticAux.normF ((k : ℝ) / (b : ℝ)) ≤
        (((ChenCoarse.raw (k * (189 / b))).Fu : ℝ) / (ChenCoarse.precision : ℝ)) /
          ((k : ℝ) / (b : ℝ)) :=
      div_le_div_of_nonneg_right hmesh hkb_pos.le
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans hdiv_le
  have h8b : 157 + 1 ≤ 8 * b := hp.2.2.2.2.1
  have hk1 := hknot j hj1 (by omega)
  have hk2 := hknot (j + 1) (by omega) (by omega)
  have hs1 : (j : ℝ) / (b : ℝ) ≤ y / (b : ℝ) := div_le_div_of_nonneg_right hyj1.le hb_pos.le
  have hs2 : y / (b : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (b : ℝ) := div_le_div_of_nonneg_right hyj2 hb_pos.le
  have hchord := CoarseAnalyticAux.normF_coarse_chord_upper hp.1 hj1 (by omega) hs1 hs2
  have hchord_eq : CoarseAnalyticAux.chord CoarseAnalyticAux.normF
        ((j : ℝ) / (b : ℝ)) (((j + 1 : ℕ) : ℝ) / (b : ℝ)) (y / (b : ℝ)) =
      (((j + 1 : ℕ) : ℝ) - y) * CoarseAnalyticAux.normF ((j : ℝ) / (b : ℝ)) +
      (y - (j : ℝ)) * CoarseAnalyticAux.normF (((j + 1 : ℕ) : ℝ) / (b : ℝ)) := by
    have hne : (j : ℝ) / (b : ℝ) ≠ ((j + 1 : ℕ) : ℝ) / (b : ℝ) := by
      push_cast; intro heq
      have h1 := (div_left_inj₀ hb_pos.ne').mp heq
      linarith
    rw [CoarseAnalyticAux.chord_eq_convex _ hne]
    push_cast
    field_simp [hb_pos.ne']
    ring
  have hker_eq : (4 / ChenCore.cutR q) * CoarseAnalyticAux.normF (y / (b : ℝ)) =
      BjsBridge.directKernel q false ((3 / 1000 : ℝ) * y) := by
    unfold CoarseAnalyticAux.normF BjsBridge.directKernel
    simp only [Bool.false_eq_true, ite_false]
    have h3b : ChenCore.cutR q = 3 * (b : ℝ) / 1000 := by
      rw [← hp.2.2.2.2.2.2.2, Rat.mkRat_eq_div]
      have h3bN : (ChenCoarse.cutAt q : ℝ) = 3 * (b : ℝ) := by exact_mod_cast hp.2.1.symm
      push_cast; rw [h3bN]
    have hy_pos : 0 < y := lt_trans (by positivity) hy1
    have harg : (3 / 1000 : ℝ) * y / ChenCore.cutR q = y / (b : ℝ) := by
      rw [h3b]; field_simp [hb_pos.ne']
    rw [harg, h3b]
    field_simp [hb_pos.ne', hy_pos.ne']
  have herr : (4 / ChenCore.cutR q) * (1 / (40000 * 8 * 21 ^ 2 : ℝ)) ≤ directErrUnit := by
    unfold directErrUnit
    have hdiv : 4 / ChenCore.cutR q ≤ 4 / (63 / 1000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp.2.2.2.2.2.2.1
    calc (4 / ChenCore.cutR q) * (1 / (40000 * 8 * 21 ^ 2 : ℝ))
        ≤ (4 / (63 / 1000 : ℝ)) * (1 / (40000 * 8 * 21 ^ 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (4 / (63 / 1000 : ℝ)) / (40000 * 8 * 21 ^ 2 : ℝ) := by ring
  have hm1 := mul_le_mul_of_nonneg_left hk1 (by linarith : 0 ≤ ((j + 1 : ℕ) : ℝ) - y)
  have hm2 := mul_le_mul_of_nonneg_left hk2 (by linarith : 0 ≤ y - (j : ℝ))
  have hmul_chord := mul_le_mul_of_nonneg_left hchord (by positivity : 0 ≤ 4 / ChenCore.cutR q)
  rw [hchord_eq] at hmul_chord
  linarith

theorem kernel_upper_nonneg {q : ℕ} (hq : q = 0 ∨ q = 1) (y : ℝ) :
    0 ≤ evalSplineK 1 (ChenCoarse.kernel q false) y / (ChenCoarse.precision : ℝ) := by
  have hp := kernel_params hq
  dsimp only at hp
  set b : ℕ := ChenCoarse.cutAt q / 3
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  refine div_nonneg ?_ hP.le
  unfold ChenCoarse.kernel
  refine evalSpline_spline_nonneg _ _ _ (fun k hk1 hk2 => ?_) y
  simp only [Bool.false_eq_true, ite_false]
  have hk1' : 1 ≤ k := le_trans hp.2.2.2.2.2.1 hk1
  have h189_pos : 1 ≤ 189 / b := by
    have : b * (189 / b) = 189 := hp.2.2.1
    nlinarith
  have hidx1 : 1 ≤ k * (189 / b) := Nat.mul_pos hk1' h189_pos
  have hidx2 : k * (189 / b) ≤ 1512 := (Nat.mul_le_mul_right (189 / b) hk2).trans hp.2.2.2.1
  have hmesh := (CoarseAnalyticAux.mesh_enclosure (k * (189 / b)) hidx1 hidx2).2.2.2
  have hFu_nn : (0 : ℚ) ≤ ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) := by
    have huF : (0 : ℝ) ≤ BjsBridge.u_F (((k * (189 / b) : ℕ) : ℝ) / 189) :=
      BjsBridge.u_F_nonneg (by positivity)
    have hR : (0 : ℝ) ≤ ((ChenCoarse.raw (k * (189 / b))).Fu : ℝ) := by
      have := huF.trans hmesh
      exact (div_nonneg_iff.mp this).resolve_right (fun h => by linarith [h.2]) |>.1
    have hZ : (0 : ℤ) ≤ (ChenCoarse.raw (k * (189 / b))).Fu := by exact_mod_cast hR
    exact_mod_cast hZ
  have hden_nn : (0 : ℚ) ≤ mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b := by
    have h1 : (0 : ℚ) ≤ mkRat (ChenCoarse.cutAt q : ℤ) 1000 := by
      rw [Rat.mkRat_eq_div]; positivity
    have h2 : (0 : ℚ) ≤ mkRat (k : ℤ) b := by
      rw [Rat.mkRat_eq_div]; positivity
    exact mul_nonneg h1 h2
  have hv_nn : (0 : ℚ) ≤ 4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
      (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b) :=
    div_nonneg (mul_nonneg (by norm_num) hFu_nn) hden_nn
  have hceil_nn : (0 : ℚ) ≤ ((4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
      (mkRat (ChenCoarse.cutAt q : ℤ) 1000 * mkRat (k : ℤ) b)).ceil : ℚ) :=
    hv_nn.trans Rat.le_ceil
  exact_mod_cast hceil_nn

end CoarseAnalyticB
