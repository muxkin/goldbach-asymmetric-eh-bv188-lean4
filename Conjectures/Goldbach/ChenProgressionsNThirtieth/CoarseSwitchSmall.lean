import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.ChenProgressionsNThirtieth.CoarseData

namespace ChenCoarse

theorem switchRankCert_le_of_int (k : ℕ) (acc cap : ℤ)
    (hacc : switchRankAcc k = acc)
    (hpos : 0 < precision ^ k * 9 ^ (2 * k) * fact (2 * k - 1) * fact k)
    (hle : 20000000000000 * acc ≤
      2333 * ((precision ^ k * 9 ^ (2 * k) * fact (2 * k - 1) * fact k : ℕ) : ℤ) * cap) :
    switchRankCert k ≤ (cap : ℚ) / 1000000000 := by
  unfold switchRankCert
  rw [hacc]
  have hth : (4 : ℚ) / theta = 20000 / 2333 := by unfold theta; decide +kernel
  rw [hth, Rat.mkRat_eq_div, div_mul_div_comm]
  set D : ℕ := precision ^ k * 9 ^ (2 * k) * fact (2 * k - 1) * fact k
  have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hpos
  have hden : (0 : ℚ) < (2333 : ℚ) * (D : ℚ) := mul_pos (by decide) hDq
  rw [div_le_div_iff₀ hden (by decide)]
  have hq : (20000000000000 : ℚ) * (acc : ℚ) ≤ 2333 * (D : ℚ) * (cap : ℚ) := by exact_mod_cast hle
  linarith

private def listLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then listLe xs ys else decide (a < b)

private def boxLe (p q : ℤ × List ℕ) : Bool := listLe p.2 q.2

private theorem foldl_add_init_s {α : Type} (g : α → ℤ) (xs : List α) (a : ℤ) :
    xs.foldl (fun acc x => acc + g x) a = a + xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (a + g x), ih (g x), Int.add_assoc]

private theorem evalWeightedSum_perm (gs : ℕ → Spline) (f : ℕ → ℕ → ℤ)
    {xs ys : List (ℤ × List ℕ)} (hp : xs.Perm ys) :
    evalWeightedSum gs f xs = evalWeightedSum gs f ys := by
  unfold evalWeightedSum
  let g : ℤ × List ℕ → ℤ := fun p => p.1 * evalPoly f (p.2.foldl (fun q i => convList q (gs i) 1000 9) initPoly)
  change xs.foldl (fun acc p => acc + g p) 0 = ys.foldl (fun acc p => acc + g p) 0
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_init_s g _ (g x), foldl_add_init_s g _ (g x), ih]
  | swap x y l =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_init_s g l (g y + g x), foldl_add_init_s g l (g x + g y), Int.add_comm (g y) (g x)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def insBox (x : ℤ × List ℕ) : List (ℤ × List ℕ) → List (ℤ × List ℕ)
  | [] => [x]
  | y :: ys => if boxLe x y then x :: y :: ys else y :: insBox x ys

private def insSort : List (ℤ × List ℕ) → List (ℤ × List ℕ)
  | [] => []
  | x :: xs => insBox x (insSort xs)

private theorem insBox_perm (x : ℤ × List ℕ) (xs : List (ℤ × List ℕ)) :
    (insBox x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insBox
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem insSort_perm (xs : List (ℤ × List ℕ)) :
    (insSort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insBox_perm x (insSort xs)).trans (List.Perm.cons x ih)

private theorem switchRankAcc_of_PT_R_perm (k : ℕ) (t : PT) (val : ℤ)
    (hsort : insSort (ptExpandR t) = weightedPosBoxes k)
    (heval : dotList (evalPT recip9Lit t) 1000 9 k = val) :
    switchRankAcc k = val := by
  have hperm : (weightedPosBoxes k).Perm (ptExpandR t) := by
    have hp := insSort_perm (ptExpandR t)
    rw [hsort] at hp
    exact hp
  rw [switchRankAcc_eq_evalWeightedSum, evalWeightedSum_perm _ _ hperm, ← evalPoly_evalPT_R, ← dotList_eq_evalPoly, heval]

private theorem switchRankCert_zero_of_empty (k : ℕ) (h : weightedPosBoxes k = []) :
    switchRankCert k = 0 := by
  have hacc : switchRankAcc k = 0 := by
    rw [switchRankAcc_eq_evalWeightedSum, h]
    rfl
  unfold switchRankCert
  rw [hacc]
  simp [mkRat]

private def tree3 : PT := (PT.node (PTList.cons 8 (PT.node (PTList.cons 4 (PT.node (PTList.cons 4 (PT.leaf 156) PTList.nil)) (PTList.cons 5 (PT.node (PTList.cons 3 (PT.leaf 426) (PTList.cons 4 (PT.leaf 738) (PTList.cons 5 (PT.leaf 582) PTList.nil)))) (PTList.cons 6 (PT.node (PTList.cons 2 (PT.leaf 672) (PTList.cons 3 (PT.leaf 1098) (PTList.cons 4 (PT.leaf 1410) (PTList.cons 5 (PT.leaf 1836) (PTList.cons 6 (PT.leaf 1254) PTList.nil)))))) (PTList.cons 7 (PT.node (PTList.cons 1 (PT.leaf 438) (PTList.cons 2 (PT.leaf 1110) (PTList.cons 3 (PT.leaf 1536) (PTList.cons 4 (PT.leaf 1848) (PTList.cons 5 (PT.leaf 2274) (PTList.cons 6 (PT.leaf 2946) (PTList.cons 7 (PT.leaf 1692) PTList.nil)))))))) (PTList.cons 8 (PT.node (PTList.cons 0 (PT.leaf 654) (PTList.cons 1 (PT.leaf 873) (PTList.cons 2 (PT.leaf 1209) (PTList.cons 3 (PT.leaf 1422) (PTList.cons 4 (PT.leaf 1578) (PTList.cons 5 (PT.leaf 1791) (PTList.cons 6 (PT.leaf 2127) (PTList.cons 7 (PT.leaf 2346) (PTList.cons 8 (PT.leaf 1000) PTList.nil)))))))))) PTList.nil)))))) PTList.nil))

private theorem sort_3 : insSort (ptExpandR tree3) = weightedPosBoxes 3 := by decide +kernel
private theorem eval_3 : dotList (evalPT recip9Lit tree3) 1000 9 3 = (168948224278957302017909262021609 : ℤ) := by decide +kernel

theorem switchRankAcc_3 : switchRankAcc 3 = (168948224278957302017909262021609 : ℤ) :=
  switchRankAcc_of_PT_R_perm 3 tree3 168948224278957302017909262021609 sort_3 eval_3

theorem switchRankCert_3_le : switchRankCert 3 ≤ (3785134667 : ℚ) / 1000000000 :=
  switchRankCert_le_of_int 3 168948224278957302017909262021609 3785134667 switchRankAcc_3 (by decide +kernel) (by decide +kernel)

private def tree5 : PT := (PT.node (PTList.cons 8 (PT.node (PTList.cons 2 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.leaf 20) PTList.nil)) PTList.nil)) (PTList.cons 2 (PT.node (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 2100) (PTList.cons 1 (PT.leaf 1800) PTList.nil))) PTList.nil)) PTList.nil))) (PTList.cons 3 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 2760) (PTList.cons 1 (PT.leaf 2100) PTList.nil))) PTList.nil)) (PTList.cons 2 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 2580) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 240) PTList.nil)) PTList.nil))) PTList.nil))) (PTList.cons 4 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 2860) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 8640) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 6480) (PTList.cons 1 (PT.leaf 20) PTList.nil))) PTList.nil))) PTList.nil))) (PTList.cons 5 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 2300) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 840) PTList.nil)) PTList.nil)) PTList.nil))) PTList.nil))))) PTList.nil))

private theorem sort_5 : insSort (ptExpandR tree5) = weightedPosBoxes 5 := by decide +kernel
private theorem eval_5 : dotList (evalPT recip9Lit tree5) 1000 9 5 = (4071782616144496140985384731082026248896382772637951400 : ℤ) := by decide +kernel

theorem switchRankAcc_5 : switchRankAcc 5 = (4071782616144496140985384731082026248896382772637951400 : ℤ) :=
  switchRankAcc_of_PT_R_perm 5 tree5 4071782616144496140985384731082026248896382772637951400 sort_5 eval_5

theorem switchRankCert_5_le : switchRankCert 5 ≤ (22989550 : ℚ) / 1000000000 :=
  switchRankCert_le_of_int 5 4071782616144496140985384731082026248896382772637951400 22989550 switchRankAcc_5 (by decide +kernel) (by decide +kernel)

private def tree6 : PT := (PT.node (PTList.cons 4 (PT.node (PTList.cons 4 (PT.node (PTList.cons 4 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.leaf 3020) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 5 (PT.node (PTList.cons 4 (PT.node (PTList.cons 3 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.leaf 4200) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 4 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 37800) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil))) (PTList.cons 5 (PT.node (PTList.cons 4 (PT.node (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 45000) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 2880) PTList.nil)) PTList.nil))) PTList.nil)) (PTList.cons 5 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 8380) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 7200) PTList.nil)) PTList.nil)) PTList.nil))) PTList.nil))) PTList.nil))) (PTList.cons 6 (PT.node (PTList.cons 4 (PT.node (PTList.cons 4 (PT.node (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 12600) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 5 (PT.node (PTList.cons 4 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 6600) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 5 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 1620) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil))) PTList.nil))) (PTList.cons 7 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.leaf 9780) PTList.nil)) (PTList.cons 2 (PT.node (PTList.cons 1 (PT.leaf 2190) PTList.nil)) PTList.nil))) PTList.nil)) PTList.nil)) (PTList.cons 3 (PT.node (PTList.cons 2 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.leaf 10200) PTList.nil)) PTList.nil)) (PTList.cons 2 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.leaf 5760) PTList.nil)) PTList.nil)) PTList.nil))) (PTList.cons 3 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.leaf 3960) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil))) (PTList.cons 4 (PT.node (PTList.cons 4 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 6300) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 19620) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 6840) PTList.nil)) PTList.nil))) PTList.nil))) PTList.nil)) (PTList.cons 5 (PT.node (PTList.cons 4 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 9240) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 5 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 2940) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil))) PTList.nil))))) (PTList.cons 8 (PT.node (PTList.cons 2 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.leaf 90) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 2 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 28260) (PTList.cons 1 (PT.leaf 16200) PTList.nil))) PTList.nil)) (PTList.cons 2 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 8460) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 32400) (PTList.cons 1 (PT.leaf 22860) PTList.nil))) (PTList.cons 2 (PT.node (PTList.cons 0 (PT.leaf 6480) (PTList.cons 1 (PT.leaf 8730) PTList.nil))) PTList.nil)))) PTList.nil))) PTList.nil))) (PTList.cons 3 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 16200) (PTList.cons 1 (PT.leaf 8460) PTList.nil))) PTList.nil)) PTList.nil)) (PTList.cons 2 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 3720) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 33480) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 70200) (PTList.cons 1 (PT.leaf 36360) PTList.nil))) PTList.nil))) (PTList.cons 2 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 38340) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 77400) (PTList.cons 1 (PT.leaf 45000) PTList.nil))) (PTList.cons 2 (PT.node (PTList.cons 0 (PT.leaf 18000) (PTList.cons 1 (PT.leaf 9360) PTList.nil))) PTList.nil)))) PTList.nil)))) (PTList.cons 3 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 1980) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 6660) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 23760) (PTList.cons 1 (PT.leaf 17040) PTList.nil))) PTList.nil))) (PTList.cons 2 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 24300) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 21240) (PTList.cons 1 (PT.leaf 12060) PTList.nil))) PTList.nil))) PTList.nil)))) PTList.nil)))) (PTList.cons 4 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 9600) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 18480) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 40680) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 27360) (PTList.cons 1 (PT.leaf 3780) PTList.nil))) PTList.nil))) PTList.nil))) (PTList.cons 2 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 6360) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 41400) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 48240) (PTList.cons 1 (PT.leaf 9120) PTList.nil))) PTList.nil))) PTList.nil))) (PTList.cons 3 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 21360) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 65520) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 69840) (PTList.cons 1 (PT.leaf 21600) PTList.nil))) PTList.nil))) (PTList.cons 2 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 15480) PTList.nil)) PTList.nil)) PTList.nil)))) (PTList.cons 4 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 19380) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 58860) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 46080) (PTList.cons 1 (PT.leaf 4560) PTList.nil))) PTList.nil))) PTList.nil))) PTList.nil)))))) (PTList.cons 5 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 10050) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 3480) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 2 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 3000) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 3 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 18000) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 18720) PTList.nil)) PTList.nil)) (PTList.cons 2 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 3600) PTList.nil)) PTList.nil)) PTList.nil)))) (PTList.cons 4 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 35400) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 70920) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.leaf 22320) PTList.nil)) PTList.nil))) PTList.nil))) (PTList.cons 5 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 16020) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.leaf 12060) PTList.nil)) PTList.nil)) PTList.nil))) PTList.nil))))))) PTList.nil))))) PTList.nil))))))

private theorem sort_6 : insSort (ptExpandR tree6) = weightedPosBoxes 6 := by decide +kernel
private theorem eval_6 : dotList (evalPT recip9Lit tree6) 1000 9 6 = (45119479622561873695987664248495478125096043917636065761393472685220 : ℤ) := by decide +kernel

theorem switchRankAcc_6 : switchRankAcc 6 = (45119479622561873695987664248495478125096043917636065761393472685220 : ℤ) :=
  switchRankAcc_of_PT_R_perm 6 tree6 45119479622561873695987664248495478125096043917636065761393472685220 sort_6 eval_6

theorem switchRankCert_6_le : switchRankCert 6 ≤ (47651987 : ℚ) / 1000000000 :=
  switchRankCert_le_of_int 6 45119479622561873695987664248495478125096043917636065761393472685220 47651987 switchRankAcc_6 (by decide +kernel) (by decide +kernel)

private def tree10 : PT := (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 0 (PT.node (PTList.cons 4 (PT.node (PTList.cons 5 (PT.leaf 23850) PTList.nil)) (PTList.cons 5 (PT.node (PTList.cons 5 (PT.leaf 37440) PTList.nil)) PTList.nil))) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.leaf 950040) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil))) (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.leaf 970200) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil))) (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 1 (PT.node (PTList.cons 2 (PT.node (PTList.cons 3 (PT.node (PTList.cons 3 (PT.leaf 31320) PTList.nil)) PTList.nil)) PTList.nil)) (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.leaf 41160) (PTList.cons 3 (PT.leaf 720720) PTList.nil))) PTList.nil)) PTList.nil)) PTList.nil))) (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.node (PTList.cons 2 (PT.leaf 536760) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil))) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)) PTList.nil)))

private theorem expand_10 : weightedPosBoxes 10 = ptExpandL tree10 := by decide +kernel
private theorem eval_10 : dotList (evalPT recip9Lit tree10) 1000 9 10 = (17573515701546148894352739173538014737823999685617194817739275168779507994995195789742006473136287527365137520220 : ℤ) := by decide +kernel

theorem switchRankAcc_10 : switchRankAcc 10 = (17573515701546148894352739173538014737823999685617194817739275168779507994995195789742006473136287527365137520220 : ℤ) :=
  switchRankAcc_of_PT_L 10 tree10 17573515701546148894352739173538014737823999685617194817739275168779507994995195789742006473136287527365137520220 expand_10 eval_10

theorem switchRankCert_10_le : switchRankCert 10 ≤ (1 : ℚ) / 1000000000 :=
  switchRankCert_le_of_int 10 17573515701546148894352739173538014737823999685617194817739275168779507994995195789742006473136287527365137520220 1 switchRankAcc_10 (by decide +kernel) (by decide +kernel)

theorem switchRankCert_4_eq : switchRankCert 4 = 0 :=
  switchRankCert_zero_of_empty 4 (by decide +kernel)

theorem switchRankCert_11_eq : switchRankCert 11 = 0 :=
  switchRankCert_zero_of_empty 11 (by decide +kernel)

theorem switchRankCert_12_eq : switchRankCert 12 = 0 :=
  switchRankCert_zero_of_empty 12 (by decide +kernel)

theorem switchRankCert_13_eq : switchRankCert 13 = 0 :=
  switchRankCert_zero_of_empty 13 (by decide +kernel)

theorem switchRankCert_14_eq : switchRankCert 14 = 0 :=
  switchRankCert_zero_of_empty 14 (by decide +kernel)

theorem switchRankCert_15_eq : switchRankCert 15 = 0 :=
  switchRankCert_zero_of_empty 15 (by decide +kernel)

end ChenCoarse
