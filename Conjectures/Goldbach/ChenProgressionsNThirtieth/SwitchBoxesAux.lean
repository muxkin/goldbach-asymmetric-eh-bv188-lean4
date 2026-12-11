import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ConvBV

open Finset Filter
open scoped BigOperators Classical

namespace SwitchBoxes

/-! ### 1. Geometric box cover parameters and definitions -/

/-- Fixed grid exponent `B = 2` (log-coordinate step `h = 1 / (1000 * ceil((log N)^3))`). -/
def gridB : ℕ := 2

/-- Grid refinement factor `M_N = max 1 (ceil ((log N) ^ (B + 1)))`. -/
noncomputable def gridScale (N : ℕ) : ℕ :=
  max 1 ⌈(Real.log (N : ℝ)) ^ (gridB + 1)⌉₊

/-- Total grid subdivisions on `[0, 1]`, aligned with `cutsNat / 1000`. -/
noncomputable def gridDiv (N : ℕ) : ℕ :=
  1000 * gridScale N

/-- Log-coordinate mesh step `h = 1 / gridDiv N`. -/
noncomputable def gridStep (N : ℕ) : ℝ :=
  1 / (gridDiv N : ℝ)

/-- Grid cell indices inside bin `i` at scale `M`. -/
def binCellRange (M i : ℕ) : Finset ℕ :=
  Finset.Ico (ChenCore.cutsNat.getD i 1000 * M) (ChenCore.cutsNat.getD (i + 1) 1000 * M)

/-- Cartesian product of bin cell ranges for occupancy `v`. -/
def rawBoxGrid (M : ℕ) : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | i :: rest =>
      (binCellRange M i).biUnion fun j =>
        (rawBoxGrid M rest).image (fun tl => j :: tl)

/-- Boxes in `rawBoxGrid M v` with coordinate sum at most `budget`. -/
def switchBoxesBudget (M : ℕ) (v : List ℕ) (budget : ℕ) : Finset (List ℕ) :=
  (rawBoxGrid M v).filter (fun r => r.sum ≤ budget)

/-- Switching geometric box cover `B(N, v)` (independent of `d, a`). -/
noncomputable def switchBoxes (N : ℕ) (v : List ℕ) : Finset (List ℕ) :=
  switchBoxesBudget (gridScale N) v (gridDiv N - 1)

/-- Positive-weight switching occupancies in `ChenCore.allSwitchOccs`. -/
def posSwitchOccs : List (List ℕ) :=
  ChenCore.allSwitchOccs.filter (fun v => decide (0 < ChenCore.weightMilli v))

/-- Real lower endpoint `N ^ (j * gridStep N)` of grid cell `j`. -/
noncomputable def cellLoR (N j : ℕ) : ℝ :=
  (N : ℝ) ^ ((j : ℝ) * gridStep N)

/-- Real upper endpoint `N ^ ((j + 1) * gridStep N)` of grid cell `j`. -/
noncomputable def cellHiR (N j : ℕ) : ℝ :=
  (N : ℝ) ^ (((j + 1 : ℕ) : ℝ) * gridStep N)

/-- Left open integer endpoint `ceil (cellLoR N j) - 1` of grid cell `j`. -/
noncomputable def cellM1 (N j : ℕ) : ℕ :=
  Nat.ceil (cellLoR N j) - 1

/-- Right closed integer endpoint `floor (cellHiR N j)` of grid cell `j`. -/
noncomputable def cellM2 (N j : ℕ) : ℕ :=
  Nat.floor (cellHiR N j)

/-- Integer interval `(cellM1 N j, cellM2 N j]` covering primes in cell `j`. -/
noncomputable def cellInterval (N j : ℕ) : Finset ℕ :=
  Finset.Ioc (cellM1 N j) (cellM2 N j)

/-- Number of ordered prime tuples in a list of intervals multiplying to `m`. -/
def countPrimeTuples : List (Finset ℕ) → ℕ → ℕ
  | [], m => if m = 1 then 1 else 0
  | I :: rest, m =>
      ∑ p ∈ I.filter Nat.Prime, if p ∣ m then countPrimeTuples rest (m / p) else 0

/-- Single-box multiplicity weight for integer `m`. -/
noncomputable def boxWeight (N : ℕ) (r : List ℕ) (m : ℕ) : ℝ :=
  (countPrimeTuples (r.map (cellInterval N)) m : ℝ)

/-- Normalized switching multiset weight for occupancy `v` at integer `m`. -/
noncomputable def switchWeight (N : ℕ) (v : List ℕ) (m : ℕ) : ℝ :=
  (∑ r ∈ switchBoxes N v, boxWeight N r m) / (ChenCore.occFact v : ℝ)

/-- Combined positive-weight switching multiset weight at integer `m`. -/
noncomputable def totalSwitchWeight (N : ℕ) (m : ℕ) : ℝ :=
  (posSwitchOccs.map (fun v => ChenCore.weightW v * switchWeight N v m)).sum

/-- Total mass of the box cover for occupancy `v` (independent of `d, a`). -/
noncomputable def switchBoxTotalMass (N : ℕ) (v : List ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (2 * N), switchWeight N v m

/-- Combined positive-weight total box mass (independent of `d, a`). -/
noncomputable def totalSwitchMass (N : ℕ) : ℝ :=
  (posSwitchOccs.map (fun v => ChenCore.weightW v * switchBoxTotalMass N v)).sum

/-- Coprime-restricted box mass for occupancy `v` and modulus `q`. -/
noncomputable def switchBoxCoprimeMass (N : ℕ) (v : List ℕ) (q : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then switchWeight N v m else 0

/-- Combined positive-weight coprime-restricted mass for modulus `q`. -/
noncomputable def totalSwitchCoprimeMass (N : ℕ) (q : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then totalSwitchWeight N m else 0

/-- Rectangular convolution AP error of a single box `r` at modulus `q`. -/
noncomputable def boxConvError (N : ℕ) (r : List ℕ) (q : ℕ) : ℝ :=
  match r with
  | [] => 0
  | j₀ :: tail =>
      ConvBV.convAPError (cellInterval N j₀)
        ((tail.map (cellM2 N)).prod)
        (fun n => (countPrimeTuples (tail.map (cellInterval N)) n : ℝ)) q

/-- Summed box convolution AP error for occupancy `v` at modulus `q`. -/
noncomputable def switchBoxError (N : ℕ) (v : List ℕ) (q : ℕ) : ℝ :=
  (∑ r ∈ switchBoxes N v, boxConvError N r q) / (ChenCore.occFact v : ℝ)

/-- Combined positive-weight box convolution AP error at modulus `q`. -/
noncomputable def switchBoxErrorSum (N : ℕ) (q : ℕ) : ℝ :=
  (posSwitchOccs.map (fun v => ChenCore.weightW v * switchBoxError N v q)).sum

/-! ### 2. Basic grid, cardinality, and nonnegativity lemmas -/

lemma gridScale_pos (N : ℕ) : 1 ≤ gridScale N :=
  le_max_left 1 _

lemma gridDiv_pos (N : ℕ) : 1000 ≤ gridDiv N := by
  unfold gridDiv
  have := gridScale_pos N
  omega

lemma gridStep_pos (N : ℕ) : 0 < gridStep N := by
  unfold gridStep
  have h : 0 < gridDiv N := by have := gridDiv_pos N; omega
  positivity

lemma gridDiv_mul_step (N : ℕ) : (gridDiv N : ℝ) * gridStep N = 1 := by
  unfold gridStep
  have h : (gridDiv N : ℝ) ≠ 0 := by
    have := gridDiv_pos N
    positivity
  field_simp

lemma gridScale_le_two_mul_log_pow {N : ℕ} (hlog : 1 ≤ Real.log (N : ℝ)) :
    (gridScale N : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ (gridB + 1) := by
  have hpow1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (gridB + 1) := one_le_pow₀ hlog
  have hceil_lt : (⌈(Real.log (N : ℝ)) ^ (gridB + 1)⌉₊ : ℝ) < (Real.log (N : ℝ)) ^ (gridB + 1) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  unfold gridScale
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

lemma gridScale_ge_log_pow (N : ℕ) :
    (Real.log (N : ℝ)) ^ (gridB + 1) ≤ (gridScale N : ℝ) := by
  unfold gridScale
  have h1 : (Real.log (N : ℝ)) ^ (gridB + 1) ≤ (⌈(Real.log (N : ℝ)) ^ (gridB + 1)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have h2 : (⌈(Real.log (N : ℝ)) ^ (gridB + 1)⌉₊ : ℝ) ≤
      ((max 1 ⌈(Real.log (N : ℝ)) ^ (gridB + 1)⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast le_max_right 1 _
  exact h1.trans h2

lemma posSwitchOccs_mem_allSwitchOccs {v : List ℕ} (hv : v ∈ posSwitchOccs) :
    v ∈ ChenCore.allSwitchOccs :=
  (List.mem_filter.mp hv).1

lemma posSwitchOccs_weightW_pos {v : List ℕ} (hv : v ∈ posSwitchOccs) :
    0 < ChenCore.weightW v := by
  have hpos : 0 < ChenCore.weightMilli v := of_decide_eq_true (List.mem_filter.mp hv).2
  unfold ChenCore.weightW
  have hR : (0 : ℝ) < (ChenCore.weightMilli v : ℝ) := by exact_mod_cast hpos
  positivity

lemma boxWeight_nonneg (N : ℕ) (r : List ℕ) (m : ℕ) : 0 ≤ boxWeight N r m := by
  unfold boxWeight
  positivity

lemma switchWeight_nonneg (N : ℕ) (v : List ℕ) (m : ℕ) : 0 ≤ switchWeight N v m := by
  unfold switchWeight
  exact div_nonneg (Finset.sum_nonneg fun _ _ => boxWeight_nonneg N _ m) (by positivity)

lemma totalSwitchWeight_nonneg (N : ℕ) (m : ℕ) : 0 ≤ totalSwitchWeight N m := by
  unfold totalSwitchWeight
  refine List.sum_nonneg ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
  exact mul_nonneg (posSwitchOccs_weightW_pos hv).le (switchWeight_nonneg N v m)

lemma boxConvError_nonneg (N : ℕ) (r : List ℕ) (q : ℕ) : 0 ≤ boxConvError N r q := by
  cases r with
  | nil => exact le_rfl
  | cons j₀ tail => exact ConvBV.convAPError_nonneg _ _ _ _

lemma switchBoxError_nonneg (N : ℕ) (v : List ℕ) (q : ℕ) : 0 ≤ switchBoxError N v q := by
  unfold switchBoxError
  exact div_nonneg (Finset.sum_nonneg fun _ _ => boxConvError_nonneg N _ q) (by positivity)

lemma switchBoxErrorSum_nonneg (N : ℕ) (q : ℕ) : 0 ≤ switchBoxErrorSum N q := by
  unfold switchBoxErrorSum
  refine List.sum_nonneg ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
  exact mul_nonneg (posSwitchOccs_weightW_pos hv).le (switchBoxError_nonneg N v q)

lemma rawBoxGrid_mem_cons {M i : ℕ} {rest r : List ℕ} :
    r ∈ rawBoxGrid M (i :: rest) ↔
      ∃ j tl, r = j :: tl ∧ j ∈ binCellRange M i ∧ tl ∈ rawBoxGrid M rest := by
  simp only [rawBoxGrid, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, tl, htl, rfl⟩
    exact ⟨j, tl, rfl, hj, htl⟩
  · rintro ⟨j, tl, rfl, hj, htl⟩
    exact ⟨j, hj, tl, htl, rfl⟩

lemma rawBoxGrid_length {M : ℕ} {v r : List ℕ} (hr : r ∈ rawBoxGrid M v) :
    r.length = v.length := by
  induction v generalizing r with
  | nil =>
    have hr' : r = [] := Finset.mem_singleton.mp hr
    subst hr'; rfl
  | cons i rest ih =>
    rcases rawBoxGrid_mem_cons.mp hr with ⟨j, tl, rfl, _, htl⟩
    simp [ih htl]

lemma rawBoxGrid_forall₂_binCellRange {M : ℕ} {v r : List ℕ} :
    r ∈ rawBoxGrid M v ↔ List.Forall₂ (fun j i => j ∈ binCellRange M i) r v := by
  induction v generalizing r with
  | nil =>
    simp [rawBoxGrid]
  | cons i rest ih =>
    rw [rawBoxGrid_mem_cons]
    constructor
    · rintro ⟨j, tl, rfl, hj, htl⟩
      exact List.Forall₂.cons hj (ih.mp htl)
    · intro h
      cases h with
      | cons hj htl => exact ⟨_, _, rfl, hj, ih.mpr htl⟩

lemma sum_switchBoxesBudget_cons (M i : ℕ) (rest : List ℕ) (budget : ℕ) (F : List ℕ → ℝ) :
    ∑ r ∈ switchBoxesBudget M (i :: rest) budget, F r =
      ∑ j ∈ (binCellRange M i).filter (fun j => j ≤ budget),
        ∑ tl ∈ switchBoxesBudget M rest (budget - j), F (j :: tl) := by
  have hEq : switchBoxesBudget M (i :: rest) budget =
      ((binCellRange M i).filter (fun j => j ≤ budget)).biUnion fun j =>
        (switchBoxesBudget M rest (budget - j)).image (fun tl => j :: tl) := by
    ext r
    simp only [switchBoxesBudget, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      rawBoxGrid_mem_cons]
    constructor
    · rintro ⟨⟨j, tl, rfl, hj, htl⟩, hsum⟩
      simp only [List.sum_cons] at hsum
      exact ⟨j, ⟨hj, by omega⟩, tl, ⟨htl, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hjb⟩, tl, ⟨htl, htsum⟩, rfl⟩
      exact ⟨⟨j, tl, rfl, hj, htl⟩, by simp only [List.sum_cons]; omega⟩
  rw [hEq, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image]
    intro tl₁ _ tl₂ _ heq
    exact (List.cons.inj heq).2
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases Finset.mem_image.mp hr₁ with ⟨tl₁, _, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨tl₂, _, heq⟩
    exact hne (List.cons.inj heq).1.symm

lemma card_rawBoxGrid_le (M : ℕ) (v : List ℕ) (hv : ∀ i ∈ v, i < 9) :
    (rawBoxGrid M v).card ≤ (1000 * M) ^ v.length := by
  induction v with
  | nil => simp [rawBoxGrid]
  | cons i rest ih =>
    have hi9 : i < 9 := hv i List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 9 := fun x hx => hv x (List.mem_cons_of_mem i hx)
    have hbin : (binCellRange M i).card ≤ 1000 * M := by
      unfold binCellRange
      rw [Nat.card_Ico]
      have hhi : ChenCore.cutsNat.getD (i + 1) 1000 ≤ 1000 := by
        interval_cases i <;> decide
      calc ChenCore.cutsNat.getD (i + 1) 1000 * M - ChenCore.cutsNat.getD i 1000 * M
          ≤ ChenCore.cutsNat.getD (i + 1) 1000 * M := Nat.sub_le _ _
        _ ≤ 1000 * M := Nat.mul_le_mul_right M hhi
    have hcard : (rawBoxGrid M (i :: rest)).card ≤
        (binCellRange M i).card * (rawBoxGrid M rest).card := by
      conv_lhs => rw [rawBoxGrid]
      calc ((binCellRange M i).biUnion fun j => (rawBoxGrid M rest).image (fun tl => j :: tl)).card
          ≤ ∑ j ∈ binCellRange M i, ((rawBoxGrid M rest).image (fun tl => j :: tl)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ binCellRange M i, (rawBoxGrid M rest).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = (binCellRange M i).card * (rawBoxGrid M rest).card := by simp
    simp only [List.length_cons, pow_succ']
    exact hcard.trans (Nat.mul_le_mul hbin (ih hrest))

/-- Polylogarithmic upper bound on the box count `|B(N, v)|` for every switching occupancy `v`. -/
theorem switch_box_count_polylog (v : List ℕ) (hv : v ∈ ChenCore.allSwitchOccs) :
    ∃ C_v : ℝ, 0 < C_v ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ((switchBoxes N v).card : ℝ) ≤ C_v * (Real.log (N : ℝ)) ^ (15 * (gridB + 1)) := by
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  refine ⟨(2000 : ℝ) ^ 15, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 1))] with N hN
  have hNe : Real.exp 1 ≤ (N : ℝ) := (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast hN)
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hNe
    rwa [Real.log_exp] at h
  have hcard_nat : (switchBoxes N v).card ≤ (gridDiv N) ^ v.length := by
    unfold switchBoxes switchBoxesBudget gridDiv
    exact (Finset.card_filter_le _ _).trans (card_rawBoxGrid_le (gridScale N) v hmem.2.2.1)
  have hdiv_le : (gridDiv N : ℝ) ≤ 2000 * (Real.log (N : ℝ)) ^ (gridB + 1) := by
    unfold gridDiv
    push_cast
    linarith [gridScale_le_two_mul_log_pow hlog]
  have hbase_ge1 : (1 : ℝ) ≤ 2000 * (Real.log (N : ℝ)) ^ (gridB + 1) := by
    have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (gridB + 1) := one_le_pow₀ hlog
    linarith
  calc ((switchBoxes N v).card : ℝ)
      ≤ (gridDiv N : ℝ) ^ v.length := by exact_mod_cast hcard_nat
    _ ≤ (2000 * (Real.log (N : ℝ)) ^ (gridB + 1)) ^ v.length :=
        pow_le_pow_left₀ (by positivity) hdiv_le _
    _ ≤ (2000 * (Real.log (N : ℝ)) ^ (gridB + 1)) ^ 15 :=
        pow_le_pow_right₀ hbase_ge1 hmem.2.1
    _ = (2000 : ℝ) ^ 15 * (Real.log (N : ℝ)) ^ (15 * (gridB + 1)) := by
        rw [mul_pow, ← pow_mul, mul_comm (gridB + 1) 15]

/-! ### 3. Prime-tuple counting, support, convolution identity, and coprime error -/

lemma countPrimeTuples_zero (L : List (Finset ℕ)) : countPrimeTuples L 0 = 0 := by
  induction L with
  | nil => simp [countPrimeTuples]
  | cons I rest ih =>
    simp only [countPrimeTuples]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [ih]

lemma countPrimeTuples_pos_bounds {L : List (Finset ℕ)} {m : ℕ}
    (hm : countPrimeTuples L m ≠ 0) :
    1 ≤ m ∧ m.primeFactors.card ≤ L.length := by
  induction L generalizing m with
  | nil =>
    simp only [countPrimeTuples] at hm
    split_ifs at hm with h1
    · subst h1; simp
    · exact absurd rfl hm
  | cons I rest ih =>
    have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ countPrimeTuples_zero (I :: rest))
    simp only [countPrimeTuples] at hm
    obtain ⟨p, hp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    split_ifs at hterm with hpm
    · obtain ⟨hq1, hqcard⟩ := ih hterm
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpm
      have hsub : m.primeFactors ⊆ insert p (m / p).primeFactors := by
        conv_lhs => rw [← hmul]
        rw [Nat.primeFactors_mul hpP.ne_zero (by omega), hpP.primeFactors]
        intro q hq
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hq ⊢
        exact hq
      have hcard : m.primeFactors.card ≤ (m / p).primeFactors.card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le p _)
      exact ⟨by omega, by simp; omega⟩
    · exact absurd rfl hterm

lemma countPrimeTuples_le_factorial (L : List (Finset ℕ)) (m : ℕ) :
    countPrimeTuples L m ≤ L.length.factorial := by
  induction L generalizing m with
  | nil =>
    simp only [countPrimeTuples, List.length_nil, Nat.factorial_zero]
    split_ifs <;> omega
  | cons I rest ih =>
    by_cases h0 : countPrimeTuples (I :: rest) m = 0
    · rw [h0]; exact Nat.zero_le _
    · have hbd := countPrimeTuples_pos_bounds h0
      have hm0 : m ≠ 0 := by omega
      simp only [countPrimeTuples]
      have hsub : (I.filter Nat.Prime).filter (fun p => p ∣ m) ⊆ m.primeFactors := by
        intro p hp
        obtain ⟨hpI, hpm⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpI).2, hpm, hm0⟩
      rw [← Finset.sum_filter]
      calc ∑ p ∈ (I.filter Nat.Prime).filter (fun p => p ∣ m), countPrimeTuples rest (m / p)
          ≤ ∑ _p ∈ (I.filter Nat.Prime).filter (fun p => p ∣ m), rest.length.factorial :=
            Finset.sum_le_sum fun p _ => ih (m / p)
        _ = ((I.filter Nat.Prime).filter (fun p => p ∣ m)).card * rest.length.factorial := by simp
        _ ≤ m.primeFactors.card * rest.length.factorial :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ (rest.length + 1) * rest.length.factorial :=
            Nat.mul_le_mul_right _ (by simpa using hbd.2)
        _ = (I :: rest).length.factorial := by simp [Nat.factorial_succ]

lemma countPrimeTuples_eq_zero_of_gt {L : List (Finset ℕ)} {U : List ℕ}
    (hU : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u) L U) {m : ℕ} (hm : U.prod < m) :
    countPrimeTuples L m = 0 := by
  induction hU generalizing m with
  | nil =>
    simp only [List.prod_nil] at hm
    have hne : m ≠ 1 := by omega
    simp [countPrimeTuples, hne]
  | @cons I u rest Us hIu hrest ih =>
    simp only [countPrimeTuples]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpI : p ∈ I := (Finset.mem_filter.mp hp).1
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hpu : p ≤ u := hIu p hpI
    split_ifs with hpm
    · simp only [List.prod_cons] at hm
      have hgt : Us.prod < m / p := by
        by_contra hle
        push Not at hle
        have h1 : m = p * (m / p) := (Nat.mul_div_cancel' hpm).symm
        have h2 : p * (m / p) ≤ u * Us.prod := Nat.mul_le_mul hpu hle
        omega
      exact ih hgt
    · rfl

lemma sum_countPrimeTuples_mul (I : Finset ℕ) (rest : List (Finset ℕ))
    {M K : ℕ} (hI : ∀ p ∈ I, p ≤ M)
    (hK : ∀ n, K < n → countPrimeTuples rest n = 0)
    (f : ℕ → ℝ) :
    ∑ x ∈ Finset.Icc 1 (M * K), f x * (countPrimeTuples (I :: rest) x : ℝ) =
      ∑ p ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
        f (p * n) * (countPrimeTuples rest n : ℝ) := by
  have h1 : ∑ x ∈ Finset.Icc 1 (M * K), f x * (countPrimeTuples (I :: rest) x : ℝ) =
      ∑ p ∈ I.filter Nat.Prime, ∑ x ∈ Finset.Icc 1 (M * K),
        if p ∣ x then f x * (countPrimeTuples rest (x / p) : ℝ) else 0 := by
    simp only [countPrimeTuples, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [h1]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpI : p ∈ I := (Finset.mem_filter.mp hp).1
  have hpP : p.Prime := (Finset.mem_filter.mp hp).2
  have hpM : p ≤ M := hI p hpI
  have hfilter : ∑ x ∈ Finset.Icc 1 (M * K),
      (if p ∣ x then f x * (countPrimeTuples rest (x / p) : ℝ) else 0) =
      ∑ x ∈ (Finset.Icc 1 (M * K)).filter (fun x => p ∣ x ∧ countPrimeTuples rest (x / p) ≠ 0),
        f x * (countPrimeTuples rest (x / p) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hpx : p ∣ x <;> by_cases hc : countPrimeTuples rest (x / p) = 0 <;> simp [hpx, hc]
  have hrhs : ∑ n ∈ Finset.Icc 1 K, f (p * n) * (countPrimeTuples rest n : ℝ) =
      ∑ n ∈ (Finset.Icc 1 K).filter (fun n => countPrimeTuples rest n ≠ 0),
        f (p * n) * (countPrimeTuples rest n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : countPrimeTuples rest n = 0 <;> simp [hc]
  rw [hfilter, hrhs]
  refine Finset.sum_bij (fun x _ => x / p) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxI, hpx, hcnt⟩ := Finset.mem_filter.mp hx
    have hq1 : 1 ≤ x / p := (countPrimeTuples_pos_bounds hcnt).1
    have hqK : x / p ≤ K := by
      by_contra hgt
      push Not at hgt
      exact hcnt (hK (x / p) hgt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqK⟩, hcnt⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Finset.mem_filter.mp hx₁).2.1
    have h2 := (Finset.mem_filter.mp hx₂).2.1
    change x₁ / p = x₂ / p at heq
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  · intro n hn
    obtain ⟨hnI, hcnt⟩ := Finset.mem_filter.mp hn
    have hn1 := (Finset.mem_Icc.mp hnI).1
    have hnK := (Finset.mem_Icc.mp hnI).2
    refine ⟨p * n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hpP.pos hn1, Nat.mul_le_mul hpM hnK⟩,
      dvd_mul_right p n, by simpa [Nat.mul_div_cancel_left n hpP.pos] using hcnt⟩,
      Nat.mul_div_cancel_left n hpP.pos⟩
  · intro x hx
    have hpx := (Finset.mem_filter.mp hx).2.1
    rw [Nat.mul_div_cancel' hpx]

lemma sum_countPrimeTuples_eq_prod_card (L : List (Finset ℕ)) (U : List ℕ)
    (hU : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u) L U) :
    ∑ x ∈ Finset.Icc 1 U.prod, (countPrimeTuples L x : ℝ) =
      (L.map (fun I => ((I.filter Nat.Prime).card : ℝ))).prod := by
  induction hU with
  | nil => simp [countPrimeTuples]
  | @cons I u rest Us hIu hrest ih =>
    simp only [List.prod_cons, List.map_cons]
    have hmul := sum_countPrimeTuples_mul I rest hIu
      (fun n hn => countPrimeTuples_eq_zero_of_gt hrest hn) (fun _ => (1 : ℝ))
    simp only [one_mul] at hmul
    rw [hmul, ← ih]
    simp [Finset.sum_const, nsmul_eq_mul]

private lemma prod_primeCard_le_of_forall₂ {L : List (Finset ℕ)} {U : List ℕ}
    (h : List.Forall₂ (fun I u => (I.filter Nat.Prime).card ≤ u) L U) :
    (L.map (fun J => ((J.filter Nat.Prime).card : ℝ))).prod ≤ (U.prod : ℝ) := by
  induction h with
  | nil => simp
  | cons hJ _ ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hJ) ih
      (List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; positivity)
      (by positivity)

lemma sum_countPrimeTuples_not_coprime_le (L : List (Finset ℕ)) (U : List ℕ)
    (hU : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u) L U)
    (hUcard : List.Forall₂ (fun I u => (I.filter Nat.Prime).card ≤ u) L U)
    {q : ℕ} (hq : 1 ≤ q) :
    ∑ x ∈ Finset.Icc 1 U.prod,
      (if ¬ Nat.Coprime x q then (countPrimeTuples L x : ℝ) else 0) ≤
    (q.primeFactors.card : ℝ) *
      ∑ a ∈ Finset.range U.length,
        ((U.eraseIdx a).prod : ℝ) := by
  induction hU with
  | nil =>
    simp [countPrimeTuples]
  | @cons I u rest Us hIu hrest ih =>
    cases hUcard with
    | cons hIcard hrestCard =>
      have ih' := ih hrestCard
      simp only [List.prod_cons]
      have hmul := sum_countPrimeTuples_mul I rest hIu
        (fun n hn => countPrimeTuples_eq_zero_of_gt hrest hn)
        (fun x => if ¬ Nat.Coprime x q then (1 : ℝ) else 0)
      have hlhs :
          ∑ x ∈ Finset.Icc 1 (u * Us.prod),
            (if ¬ Nat.Coprime x q then (countPrimeTuples (I :: rest) x : ℝ) else 0) =
          ∑ p ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 Us.prod,
            if ¬ Nat.Coprime (p * n) q then (countPrimeTuples rest n : ℝ) else 0 := by
        have h1 : ∀ x, (if ¬ Nat.Coprime x q then (countPrimeTuples (I :: rest) x : ℝ) else 0) =
            (if ¬ Nat.Coprime x q then (1 : ℝ) else 0) * (countPrimeTuples (I :: rest) x : ℝ) := by
          intro x; split_ifs <;> simp
        simp_rw [h1]
        rw [hmul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> simp
      rw [hlhs]
      have hsplit :
          ∑ p ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 Us.prod,
            (if ¬ Nat.Coprime (p * n) q then (countPrimeTuples rest n : ℝ) else 0) ≤
          (∑ p ∈ (I.filter Nat.Prime).filter (fun p => ¬ Nat.Coprime p q),
            ∑ n ∈ Finset.Icc 1 Us.prod, (countPrimeTuples rest n : ℝ)) +
          (∑ _p ∈ I.filter Nat.Prime,
            ∑ n ∈ Finset.Icc 1 Us.prod,
              if ¬ Nat.Coprime n q then (countPrimeTuples rest n : ℝ) else 0) := by
        conv_rhs => rw [Finset.sum_filter]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hcop : Nat.Coprime p q
        · rw [ite_eq_right (not_not.mpr hcop), zero_add]
          refine Finset.sum_le_sum fun n _ => ?_
          have hiff : ¬ Nat.Coprime (p * n) q ↔ ¬ Nat.Coprime n q :=
            not_congr (by rw [Nat.coprime_mul_iff_left]; exact and_iff_right hcop)
          rw [if_congr hiff rfl rfl]
        · rw [ite_eq_left hcop]
          have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 Us.prod,
              if ¬ Nat.Coprime n q then (countPrimeTuples rest n : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          have hle : ∑ n ∈ Finset.Icc 1 Us.prod,
              (if ¬ Nat.Coprime (p * n) q then (countPrimeTuples rest n : ℝ) else 0) ≤
              ∑ n ∈ Finset.Icc 1 Us.prod, (countPrimeTuples rest n : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) (countPrimeTuples rest n)]
          linarith
      have hpart1 :
          (∑ p ∈ (I.filter Nat.Prime).filter (fun p => ¬ Nat.Coprime p q),
            ∑ n ∈ Finset.Icc 1 Us.prod, (countPrimeTuples rest n : ℝ)) ≤
          (q.primeFactors.card : ℝ) * (Us.prod : ℝ) := by
        rw [sum_countPrimeTuples_eq_prod_card rest Us hrest]
        have hsub : (I.filter Nat.Prime).filter (fun p => ¬ Nat.Coprime p q) ⊆ q.primeFactors := by
          intro p hp
          obtain ⟨hpI, hncop⟩ := Finset.mem_filter.mp hp
          have hpP : p.Prime := (Finset.mem_filter.mp hpI).2
          have hdvd : p ∣ q := by
            by_contra hndvd
            exact hncop (hpP.coprime_iff_not_dvd.mpr hndvd)
          exact Nat.mem_primeFactors.mpr ⟨hpP, hdvd, by omega⟩
        have hprod_le : (rest.map (fun J => ((J.filter Nat.Prime).card : ℝ))).prod ≤ (Us.prod : ℝ) :=
          prod_primeCard_le_of_forall₂ hrestCard
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast Finset.card_le_card hsub) hprod_le
          (List.prod_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; positivity)
          (by positivity)
      have hpart2 :
          (∑ _p ∈ I.filter Nat.Prime,
            ∑ n ∈ Finset.Icc 1 Us.prod,
              if ¬ Nat.Coprime n q then (countPrimeTuples rest n : ℝ) else 0) ≤
          (q.primeFactors.card : ℝ) *
            ∑ a ∈ Finset.range Us.length, ((u * (Us.eraseIdx a).prod : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        calc ((I.filter Nat.Prime).card : ℝ) *
              (∑ n ∈ Finset.Icc 1 Us.prod,
                if ¬ Nat.Coprime n q then (countPrimeTuples rest n : ℝ) else 0)
            ≤ (u : ℝ) * ((q.primeFactors.card : ℝ) *
                ∑ a ∈ Finset.range Us.length, ((Us.eraseIdx a).prod : ℝ)) :=
              mul_le_mul (by exact_mod_cast hIcard) ih'
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
          _ = (q.primeFactors.card : ℝ) *
                ∑ a ∈ Finset.range Us.length, ((u * (Us.eraseIdx a).prod : ℕ) : ℝ) := by
              rw [← mul_assoc, mul_comm (u : ℝ), mul_assoc, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      have hrhs_split :
          ∑ a ∈ Finset.range (u :: Us).length, (((u :: Us).eraseIdx a).prod : ℝ) =
          (Us.prod : ℝ) + ∑ a ∈ Finset.range Us.length, ((u * (Us.eraseIdx a).prod : ℕ) : ℝ) := by
        simp [List.length_cons, Finset.sum_range_succ', add_comm, List.eraseIdx_cons_succ, List.prod_cons]
      rw [hrhs_split, mul_add]
      linarith

/-! ### 4. Box endpoint bounds and exact covering inequality -/

lemma cellLoR_ge_t0 {N j i : ℕ} (hN : 1 ≤ N) (hi : i < 9)
    (hj : j ∈ binCellRange (gridScale N) i) :
    (N : ℝ) ^ ChenCore.t0 ≤ cellLoR N j := by
  have hlo := (Finset.mem_Ico.mp hj).1
  have hcut : 63 ≤ ChenCore.cutsNat.getD i 1000 := by
    interval_cases i <;> decide
  have hj63 : 63 * gridScale N ≤ j := (Nat.mul_le_mul_right _ hcut).trans hlo
  have hexp : ChenCore.t0 ≤ (j : ℝ) * gridStep N := by
    unfold ChenCore.t0 gridStep gridDiv
    have hMpos : (0 : ℝ) < (gridScale N : ℝ) := by
      have := gridScale_pos N; positivity
    have hjR : (63 : ℝ) * (gridScale N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj63
    push_cast
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hexp

lemma box_prod_cellHiR_le_two_mul (N : ℕ) (hN : 1 ≤ N) {v r : List ℕ}
    (hv : v ∈ ChenCore.allSwitchOccs) (hr : r ∈ switchBoxes N v) :
    (r.map (cellHiR N)).prod ≤ 2 * (N : ℝ) := by
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  have hrraw : r ∈ rawBoxGrid (gridScale N) v := (Finset.mem_filter.mp hr).1
  have hrsum : r.sum ≤ gridDiv N - 1 := (Finset.mem_filter.mp hr).2
  have hrlen : r.length = v.length := rawBoxGrid_length hrraw
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hprod_eq : ∀ l : List ℕ,
      (l.map (cellHiR N)).prod = (N : ℝ) ^ (((l.sum + l.length : ℕ) : ℝ) * gridStep N) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, cellHiR, ih, List.sum_cons, List.length_cons]
      rw [← Real.rpow_add hNpos]
      congr 1
      push_cast
      ring
  rw [hprod_eq]
  have hsum_le : r.sum + r.length ≤ gridDiv N + 15 := by
    have := gridDiv_pos N
    omega
  have hexp : (((r.sum + r.length : ℕ) : ℝ) * gridStep N) ≤ 1 + 15 * gridStep N := by
    have h1 : ((r.sum + r.length : ℕ) : ℝ) ≤ (gridDiv N : ℝ) + 15 := by exact_mod_cast hsum_le
    calc (((r.sum + r.length : ℕ) : ℝ) * gridStep N)
        ≤ ((gridDiv N : ℝ) + 15) * gridStep N :=
          mul_le_mul_of_nonneg_right h1 (gridStep_pos N).le
      _ = (gridDiv N : ℝ) * gridStep N + 15 * gridStep N := by ring
      _ = 1 + 15 * gridStep N := by rw [gridDiv_mul_step N]
  have hpow1 : (N : ℝ) ^ (((r.sum + r.length : ℕ) : ℝ) * gridStep N) ≤
      (N : ℝ) ^ (1 + 15 * gridStep N) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp
  have h15_le : 15 * gridStep N * Real.log (N : ℝ) ≤ Real.log 2 := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv_ge : (1000 : ℝ) * max 1 (Real.log (N : ℝ)) ≤ (gridDiv N : ℝ) := by
      unfold gridDiv
      push_cast
      have h1 : (1 : ℝ) ≤ (gridScale N : ℝ) := by exact_mod_cast gridScale_pos N
      have h2 : Real.log (N : ℝ) ≤ (gridScale N : ℝ) := by
        by_cases hl : Real.log (N : ℝ) ≤ 1
        · linarith
        · push Not at hl
          have hpow : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (gridB + 1) := by
            simpa using le_self_pow₀ hl.le (by decide : gridB + 1 ≠ 0)
          exact hpow.trans (gridScale_ge_log_pow N)
      have hmax : max 1 (Real.log (N : ℝ)) ≤ (gridScale N : ℝ) := max_le h1 h2
      linarith
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hratio : Real.log (N : ℝ) / (gridDiv N : ℝ) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by have := gridDiv_pos N; positivity) (by norm_num)]
      have : Real.log (N : ℝ) ≤ max 1 (Real.log (N : ℝ)) := le_max_right _ _
      linarith
    unfold gridStep
    have : 15 * (1 / (gridDiv N : ℝ)) * Real.log (N : ℝ) =
        15 * (Real.log (N : ℝ) / (gridDiv N : ℝ)) := by ring
    rw [this]
    linarith
  have hfactor : (N : ℝ) ^ (15 * gridStep N) ≤ 2 := by
    rw [Real.rpow_def_of_pos hNpos, mul_comm (Real.log (N : ℝ))]
    calc Real.exp (15 * gridStep N * Real.log (N : ℝ))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h15_le
      _ = 2 := Real.exp_log (by norm_num)
  calc (N : ℝ) ^ (((r.sum + r.length : ℕ) : ℝ) * gridStep N)
      ≤ (N : ℝ) ^ (1 + 15 * gridStep N) := hpow1
    _ = (N : ℝ) * (N : ℝ) ^ (15 * gridStep N) := by rw [Real.rpow_add hNpos, Real.rpow_one]
    _ ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left hfactor hNpos.le
    _ = 2 * (N : ℝ) := by ring

lemma box_prod_cellM2_le_two_mul (N : ℕ) {v r : List ℕ}
    (hv : v ∈ ChenCore.allSwitchOccs) (hr : r ∈ switchBoxes N v) :
    (r.map (cellM2 N)).prod ≤ 2 * N := by
  by_cases hN0 : N = 0
  · subst hN0
    have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
    have hrlen : r.length = v.length := rawBoxGrid_length (Finset.mem_filter.mp hr).1
    cases r with
    | nil => simp at hrlen; omega
    | cons j tl =>
      have hpos : (0 : ℝ) < (((j + 1 : ℕ) : ℝ) * gridStep 0) :=
        mul_pos (by positivity) (gridStep_pos 0)
      have hhi0 : cellHiR 0 j = 0 := by
        unfold cellHiR
        simpa using Real.zero_rpow hpos.ne'
      have hm2 : cellM2 0 j = 0 := by simp [cellM2, hhi0]
      simp [hm2]
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hleR : ((r.map (cellM2 N)).prod : ℝ) ≤ (r.map (cellHiR N)).prod := by
      rw [Nat.cast_list_prod, List.map_map]
      clear hr hv hN0 hN1
      induction r with
      | nil => simp
      | cons j tl ih =>
        simp only [List.map_cons, List.prod_cons, Function.comp_apply]
        have hj : (cellM2 N j : ℝ) ≤ cellHiR N j :=
          Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        exact mul_le_mul hj ih
          (List.prod_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
            exact Nat.cast_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hbound := hleR.trans (box_prod_cellHiR_le_two_mul N hN1 hv hr)
    exact_mod_cast hbound

lemma boxWeight_eq_zero_of_gt (N : ℕ) {v r : List ℕ}
    (hv : v ∈ ChenCore.allSwitchOccs) (hr : r ∈ switchBoxes N v)
    {m : ℕ} (hm : m = 0 ∨ 2 * N < m) :
    boxWeight N r m = 0 := by
  unfold boxWeight
  rcases hm with rfl | hgt
  · simp [countPrimeTuples_zero]
  · have hU : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u)
        (r.map (cellInterval N)) (r.map (cellM2 N)) := by
      clear hr hv hgt
      induction r with
      | nil => exact List.Forall₂.nil
      | cons j tl ih =>
        refine List.Forall₂.cons (fun p hp => (Finset.mem_Ioc.mp hp).2) ih
    have hprod_lt : (r.map (cellM2 N)).prod < m :=
      lt_of_le_of_lt (box_prod_cellM2_le_two_mul N hv hr) hgt
    rw [countPrimeTuples_eq_zero_of_gt hU hprod_lt]
    simp

lemma switchWeight_eq_zero_of_gt (N : ℕ) {v : List ℕ} (hv : v ∈ ChenCore.allSwitchOccs)
    {m : ℕ} (hm : m = 0 ∨ 2 * N < m) :
    switchWeight N v m = 0 := by
  unfold switchWeight
  have hsum : ∑ r ∈ switchBoxes N v, boxWeight N r m = 0 :=
    Finset.sum_eq_zero fun r hr => boxWeight_eq_zero_of_gt N hv hr hm
  rw [hsum, zero_div]

lemma totalSwitchWeight_eq_zero_of_gt (N : ℕ) {m : ℕ} (hm : m = 0 ∨ 2 * N < m) :
    totalSwitchWeight N m = 0 := by
  unfold totalSwitchWeight
  refine List.sum_eq_zero ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
  rw [switchWeight_eq_zero_of_gt N (posSwitchOccs_mem_allSwitchOccs hv) hm, mul_zero]

lemma switchBoxTotalMass_eq_prod_sum (N : ℕ) {v : List ℕ} (hv : v ∈ ChenCore.allSwitchOccs) :
    switchBoxTotalMass N v =
      (∑ r ∈ switchBoxes N v,
        (r.map (fun j => (((cellInterval N j).filter Nat.Prime).card : ℝ))).prod) /
        (ChenCore.occFact v : ℝ) := by
  unfold switchBoxTotalMass switchWeight
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hU : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u)
      (r.map (cellInterval N)) (r.map (cellM2 N)) := by
    clear hr hv
    induction r with
    | nil => exact List.Forall₂.nil
    | cons j tl ih =>
      refine List.Forall₂.cons (fun p hp => (Finset.mem_Ioc.mp hp).2) ih
  have hsub : Finset.Icc 1 (r.map (cellM2 N)).prod ⊆ Finset.Icc 1 (2 * N) :=
    Finset.Icc_subset_Icc_right (box_prod_cellM2_le_two_mul N hv hr)
  have hsum_eq : ∑ m ∈ Finset.Icc 1 (2 * N), boxWeight N r m =
      ∑ m ∈ Finset.Icc 1 (r.map (cellM2 N)).prod,
        (countPrimeTuples (r.map (cellInterval N)) m : ℝ) := by
    symm
    refine Finset.sum_subset hsub fun m _ hnot => ?_
    have hgt : (r.map (cellM2 N)).prod < m := by
      simp only [Finset.mem_Icc, not_and, not_le] at hnot
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp ‹_›).1
      exact hnot hm1
    rw [countPrimeTuples_eq_zero_of_gt hU hgt]
    simp
  rw [hsum_eq, sum_countPrimeTuples_eq_prod_card _ _ hU, List.map_map]
  rfl

/-! ### 5. Covering inequality for `ChenCore.roughSqfreeGe3Cand` -/

private lemma binOf_spec_of_bounds {N p : ℕ} (_hN : 2 ≤ N)
    (hlo : (N : ℝ) ^ ChenCore.t0 ≤ (p : ℝ)) (hhi : (p : ℝ) < (N : ℝ)) :
    ChenCore.binOf N p < 9 ∧
      (N : ℝ) ^ ChenCore.cutR (ChenCore.binOf N p) ≤ (p : ℝ) ∧
      (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (ChenCore.binOf N p + 1) := by
  let pred : ℕ → Bool := fun i =>
    decide ((N : ℝ) ^ ChenCore.cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (i + 1))
  have hex : ∃ i ∈ List.range 9, pred i = true := by
    have h9 : (p : ℝ) < (N : ℝ) ^ ChenCore.cutR 9 := by
      rw [ChenCore.cutR_nine, Real.rpow_one]; exact hhi
    have hex_lt : ∃ k : ℕ, k < 9 ∧ (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (k + 1) := ⟨8, by omega, h9⟩
    let i := Nat.find hex_lt
    have hi_spec := Nat.find_spec hex_lt
    have hi_lo : (N : ℝ) ^ ChenCore.cutR i ≤ (p : ℝ) := by
      by_cases hi0 : i = 0
      · rw [hi0, ChenCore.cutR_zero]; exact hlo
      · have hprev : ¬ (i - 1 < 9 ∧ (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (i - 1 + 1)) :=
          Nat.find_min hex_lt (by omega)
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub] at hprev
        push Not at hprev
        exact hprev (by omega)
    exact ⟨i, List.mem_range.mpr hi_spec.1, decide_eq_true ⟨hi_lo, hi_spec.2⟩⟩
  have hne : (List.range 9).find? pred ≠ none := by
    intro hnone
    rcases hex with ⟨i, hi, hpi⟩
    have := List.find?_eq_none.mp hnone i hi
    simp [hpi] at this
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
  have hmem : i ∈ List.range 9 := List.mem_of_find?_eq_some hi
  have hpi : pred i = true := List.find?_some hi
  have hbd : (N : ℝ) ^ ChenCore.cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (i + 1) :=
    of_decide_eq_true hpi
  have hbin : ChenCore.binOf N p = i := by
    unfold ChenCore.binOf
    change ((List.range 9).find? pred).getD 9 = i
    rw [hi]
    rfl
  rw [hbin]
  exact ⟨List.mem_range.mp hmem, hbd.1, hbd.2⟩

private lemma prod_primeFactors_eq_self_of_sqfree {m : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m) :
    ∏ q ∈ m.primeFactors, q = m := by
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hpow1 : ∀ q ∈ m.primeFactors, q ^ (m.factorization q) = q := by
    intro q hq
    have hle1 : m.factorization q ≤ 1 := (Nat.squarefree_iff_factorization_le_one hm0).mp hsq q
    have hge1 : 1 ≤ m.factorization q := by
      have hmem : q ∈ m.factorization.support := (Nat.support_factorization m).symm ▸ hq
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    rw [le_antisymm hle1 hge1, pow_one]
  calc ∏ q ∈ m.primeFactors, q
      = ∏ q ∈ m.primeFactors, q ^ (m.factorization q) :=
        Finset.prod_congr rfl fun q hq => (hpow1 q hq).symm
    _ = m := hfac

private lemma sum_cutsNat_lt_1000_of_roughSqfree {N d a m : ℕ} (hN : 4 ≤ N)
    (hm : m ∈ ChenCore.roughSqfreeGe3Cand N d a) :
    ((ChenCore.occVec N m).map (fun i => ChenCore.cutsNat.getD i 1000)).sum < 1000 := by
  rcases Finset.mem_filter.mp hm with ⟨hmR, hsq, _⟩
  rcases Finset.mem_filter.mp hmR with ⟨hmsh, hrough⟩
  have hbd := ChenCore.shiftedCand_mem_bounds hN hmsh
  have hm0 : m ≠ 0 := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hperm : List.Perm (ChenCore.occVec N m) (m.primeFactors.toList.map (ChenCore.binOf N)) :=
    List.mergeSort_perm _ _
  have hsum_eq : ((ChenCore.occVec N m).map (fun i => ChenCore.cutsNat.getD i 1000)).sum =
      ∑ q ∈ m.primeFactors, ChenCore.cutsNat.getD (ChenCore.binOf N q) 1000 := by
    rw [(hperm.map _).sum_eq, List.map_map]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hcast_sum : (((ChenCore.occVec N m).map (fun i => ChenCore.cutsNat.getD i 1000)).sum : ℝ) / 1000 =
      ∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q) := by
    rw [hsum_eq, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold ChenCore.cutR ChenCore.cutRat
    push_cast
    rfl
  have hprod_lt : (N : ℝ) ^ (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q)) < (N : ℝ) := by
    have hle : (N : ℝ) ^ (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q)) ≤
        ∏ q ∈ m.primeFactors, (q : ℝ) := by
      rw [Real.rpow_sum_of_pos hNpos]
      refine Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hNpos.le _) fun q hq => ?_
      have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      have hqlt : (q : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_le_of_lt hqle hbd.2.2)
      exact (binOf_spec_of_bounds (by omega) (hrough q hq) hqlt).2.1
    have hprod_m : ∏ q ∈ m.primeFactors, (q : ℝ) = (m : ℝ) := by
      rw [← Nat.cast_prod, prod_primeFactors_eq_self_of_sqfree hm0 hsq]
    have hmN : (m : ℝ) < (N : ℝ) := by exact_mod_cast hbd.2.2
    linarith
  have hexp_lt : (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q)) < 1 := by
    by_contra hge
    push Not at hge
    have : (N : ℝ) ≤ (N : ℝ) ^ (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q)) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1.le hge
    linarith
  rw [← hcast_sum] at hexp_lt
  have hR : (((ChenCore.occVec N m).map (fun i => ChenCore.cutsNat.getD i 1000)).sum : ℝ) < 1000 := by
    linarith
  exact_mod_cast hR

/-- Every rough squarefree candidate with `≥ 3` prime factors either has its occupancy vector
in `ChenCore.allSwitchOccs`, or satisfies `m < N ^ (999 / 1000)`. -/
theorem occVec_mem_allSwitchOccs_or_lt {N d a m : ℕ} (hN : 4 ≤ N)
    (hm : m ∈ ChenCore.roughSqfreeGe3Cand N d a) :
    ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∨ (m : ℝ) < (N : ℝ) ^ (999 / 1000 : ℝ) := by
  rcases Finset.mem_filter.mp hm with ⟨hmR, hsq, hcard3⟩
  rcases Finset.mem_filter.mp hmR with ⟨hmsh, hrough⟩
  have hbd := ChenCore.shiftedCand_mem_bounds hN hmsh
  have hm0 : m ≠ 0 := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  set v := ChenCore.occVec N m
  have hlen3 : 3 ≤ v.length := by rw [ChenCore.occVec_length]; exact hcard3
  have hlen15 : v.length ≤ 15 := by
    rw [ChenCore.occVec_length]
    exact ChenCore.primeFactors_card_le_15_of_roughCand hN hmR
  have hperm : List.Perm v (m.primeFactors.toList.map (ChenCore.binOf N)) :=
    List.mergeSort_perm _ _
  have hv9 : ∀ x ∈ v, x < 9 := by
    intro x hx
    have hx' := hperm.subset hx
    rcases List.mem_map.mp hx' with ⟨q, hq, rfl⟩
    have hqm : q ∈ m.primeFactors := Finset.mem_toList.mp hq
    have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqm)
    exact (binOf_spec_of_bounds (by omega) (hrough q hqm)
      (by exact_mod_cast lt_of_le_of_lt hqle hbd.2.2)).1
  have hpw : v.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (trans := by intro a b c h1 h2; simp at h1 h2 ⊢; omega)
      (total := by intro a b; simp; omega)
      (m.primeFactors.toList.map (ChenCore.binOf N))
    exact h.imp fun {a b} hab => of_decide_eq_true hab
  have hlo : (v.map (fun i => ChenCore.cutsNat.getD i 1000)).sum < 1000 :=
    sum_cutsNat_lt_1000_of_roughSqfree hN hm
  by_cases hhi : 1000 < (v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum
  · exact Or.inl ((ChenCore.mem_allSwitchOccs_iff v).mpr ⟨hlen3, hlen15, hv9, hpw, hlo, hhi⟩)
  · right
    have hhi999 : (v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum ≤ 999 := by
      have hnot8 : 8 ∉ v := by
        intro h8
        have hsum_ge : 1000 + 81 ≤ (v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum := by
          obtain ⟨l₁, l₂, hv_eq⟩ := List.append_of_mem h8
          have hlen_other : 2 ≤ l₁.length + l₂.length := by
            have := congrArg List.length hv_eq
            simp at this
            omega
          have hge81 : ∀ l : List ℕ, 81 * l.length ≤ (l.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ihl =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have hx81 : 81 ≤ ChenCore.cutsNat.getD (x + 1) 1000 := by
                match x with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
                | x + 9 => simp [ChenCore.cutsNat, List.getD]
              omega
          rw [hv_eq]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          have h8val : ChenCore.cutsNat.getD (8 + 1) 1000 = 1000 := by decide
          have h1 := hge81 l₁
          have h2 := hge81 l₂
          omega
        omega
      have hdvd9 : 9 ∣ (v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum := by
        have hgen : ∀ l : List ℕ, (∀ x ∈ l, x < 8) →
            9 ∣ (l.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons x xs ihl =>
            intro hxs
            simp only [List.map_cons, List.sum_cons]
            have hx8 : x < 8 := hxs x List.mem_cons_self
            have h9x : 9 ∣ ChenCore.cutsNat.getD (x + 1) 1000 := by
              interval_cases x <;> decide
            exact dvd_add h9x (ihl fun y hy => hxs y (List.mem_cons_of_mem x hy))
        exact hgen v fun x hx => by have := hv9 x hx; have hne : x ≠ 8 := fun h => hnot8 (h ▸ hx); omega
      rcases hdvd9 with ⟨k, hk⟩
      omega
    have hsum_hi_eq : ((v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum : ℝ) / 1000 =
        ∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q + 1) := by
      have hnat : (v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum =
          ∑ q ∈ m.primeFactors, ChenCore.cutsNat.getD (ChenCore.binOf N q + 1) 1000 := by
        rw [(hperm.map _).sum_eq, List.map_map]
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [hnat, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold ChenCore.cutR ChenCore.cutRat
      push_cast
      rfl
    have hm_lt : (m : ℝ) < (N : ℝ) ^ (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q + 1)) := by
      have hprod_m : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ) := by
        rw [← Nat.cast_prod, prod_primeFactors_eq_self_of_sqfree hm0 hsq]
      rw [hprod_m, Real.rpow_sum_of_pos hNpos]
      have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      have hlt_each : ∀ q ∈ m.primeFactors, (q : ℝ) < (N : ℝ) ^ ChenCore.cutR (ChenCore.binOf N q + 1) := by
        intro q hq
        have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
        exact (binOf_spec_of_bounds (by omega) (hrough q hq)
          (by exact_mod_cast lt_of_le_of_lt hqle hbd.2.2)).2.2
      have hprod_strict : ∀ s : Finset ℕ, s.Nonempty →
          (∀ q ∈ s, (0 : ℝ) < (q : ℝ)) →
          (∀ q ∈ s, (q : ℝ) < (N : ℝ) ^ ChenCore.cutR (ChenCore.binOf N q + 1)) →
          ∏ q ∈ s, (q : ℝ) < ∏ q ∈ s, (N : ℝ) ^ ChenCore.cutR (ChenCore.binOf N q + 1) := by
        intro s hs hpos hlt
        induction s using Finset.induction_on with
        | empty => simp at hs
        | insert a t hat ih =>
          rw [Finset.prod_insert hat, Finset.prod_insert hat]
          have ha_pos := hpos a (Finset.mem_insert_self a t)
          have ha_lt := hlt a (Finset.mem_insert_self a t)
          by_cases ht : t = ∅
          · subst ht; simpa using ha_lt
          · have hih := ih (Finset.nonempty_iff_ne_empty.mpr ht)
              (fun q hq => hpos q (Finset.mem_insert_of_mem hq))
              (fun q hq => hlt q (Finset.mem_insert_of_mem hq))
            have ht_pos : 0 < ∏ q ∈ t, (q : ℝ) :=
              Finset.prod_pos fun q hq => hpos q (Finset.mem_insert_of_mem hq)
            exact mul_lt_mul'' ha_lt hih ha_pos.le ht_pos.le
      exact hprod_strict m.primeFactors hne
        (fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos) hlt_each
    have hexp_le : (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q + 1)) ≤ 999 / 1000 := by
      rw [← hsum_hi_eq]
      have hR : ((v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum : ℝ) ≤ 999 := by
        exact_mod_cast hhi999
      linarith
    exact lt_of_lt_of_le hm_lt (Real.rpow_le_rpow_of_exponent_le hN1.le hexp_le)

/-- Uniform bound on rough squarefree candidates whose occupancy vector lies outside `allSwitchOccs`. -/
theorem sum_roughSqfreeGe3_not_mem_allSwitchOccs_le {N d a : ℕ}
    (hN : 4 ≤ N) (hd : 1 ≤ d) (hdN : d ≤ N) (ha : a < d) :
    ∑ m ∈ (ChenCore.roughSqfreeGe3Cand N d a).filter
        (fun m => ChenCore.occVec N m ∉ ChenCore.allSwitchOccs),
        max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤
      576 * ((N : ℝ) ^ (999 / 1000 : ℝ) / (d : ℝ) + 1) := by
  let S := (ChenCore.roughSqfreeGe3Cand N d a).filter
    (fun m => ChenCore.occVec N m ∉ ChenCore.allSwitchOccs)
  have hterm : ∀ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤ 576 := by
    intro m hm
    have hmR : m ∈ ChenCore.roughCand N d a := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hlen : (ChenCore.occVec N m).length ≤ 15 := by
      rw [ChenCore.occVec_length]
      exact ChenCore.primeFactors_card_le_15_of_roughCand hN hmR
    exact max_le ((le_abs_self _).trans (ChenCore.abs_weightW_le_576 hlen)) (by norm_num)
  have hsum_le : ∑ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤ 576 * (S.card : ℝ) := by
    calc ∑ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0
        ≤ ∑ _m ∈ S, (576 : ℝ) := Finset.sum_le_sum hterm
      _ = 576 * (S.card : ℝ) := by simp [mul_comm]
  let B := ⌊(N : ℝ) ^ (999 / 1000 : ℝ)⌋₊
  have hcard : S.card ≤ B / d + 1 := by
    refine Finset.card_le_card_of_injOn (fun m => m / d) (t := Finset.range (B / d + 1)) ?_ ?_ |>.trans (by simp)
    · intro m hm
      have hm_ge3 := (Finset.mem_filter.mp hm).1
      have hnot := (Finset.mem_filter.mp hm).2
      have hlt : (m : ℝ) < (N : ℝ) ^ (999 / 1000 : ℝ) :=
        (occVec_mem_allSwitchOccs_or_lt hN hm_ge3).resolve_left hnot
      have hmB : m ≤ B := Nat.le_floor hlt.le
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmB))
    · intro m₁ hm₁ m₂ hm₂ heq
      have hmod : ∀ m ∈ S, Nat.mod m d = Nat.mod (N - a) d := by
        intro m hm
        have hmsh : m ∈ ChenCore.shiftedCand N d a :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
        rcases Finset.mem_image.mp hmsh with ⟨p, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hpIcc, _, hpmod, _⟩
        have hpN : p ≤ N := by have := (Finset.mem_Icc.mp hpIcc).2; omega
        have haN : a ≤ N := by omega
        have hpa : p ≡ a [MOD d] := by
          change p % d = a % d
          rw [Nat.mod_eq_of_lt ha]
          exact hpmod
        have hadd : (N - p) + p ≡ (N - a) + a [MOD d] := by
          rw [Nat.sub_add_cancel hpN, Nat.sub_add_cancel haN]
        exact Nat.ModEq.add_right_cancel hpa hadd
      change m₁ / d = m₂ / d at heq
      calc m₁ = Nat.mod m₁ d + d * (m₁ / d) := (Nat.mod_add_div m₁ d).symm
        _ = Nat.mod m₂ d + d * (m₂ / d) := by rw [hmod m₁ hm₁, hmod m₂ hm₂, heq]
        _ = m₂ := Nat.mod_add_div m₂ d
  have hcardR : (S.card : ℝ) ≤ (N : ℝ) ^ (999 / 1000 : ℝ) / (d : ℝ) + 1 := by
    have h1 : (S.card : ℝ) ≤ ((B / d : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    have h2 : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / (d : ℝ) := Nat.cast_div_le
    have h3 : (B : ℝ) / (d : ℝ) ≤ (N : ℝ) ^ (999 / 1000 : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    linarith
  linarith

private def primeTupleSet : List (Finset ℕ) → ℕ → Finset (List ℕ)
  | [], m => if m = 1 then {[]} else ∅
  | I :: rest, m =>
      (I.filter (fun p => p.Prime ∧ p ∣ m)).biUnion fun p =>
        (primeTupleSet rest (m / p)).image (fun tl => p :: tl)

private lemma card_primeTupleSet (L : List (Finset ℕ)) (m : ℕ) :
    (primeTupleSet L m).card = countPrimeTuples L m := by
  induction L generalizing m with
  | nil =>
    simp only [primeTupleSet, countPrimeTuples]
    split_ifs <;> simp
  | cons I rest ih =>
    simp only [primeTupleSet, countPrimeTuples]
    rw [Finset.card_biUnion]
    · have hfilt : I.filter (fun p => p.Prime ∧ p ∣ m) = (I.filter Nat.Prime).filter (fun p => p ∣ m) := by
        ext p; simp only [Finset.mem_filter]; tauto
      rw [hfilt, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      rcases Finset.mem_image.mp hl₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private lemma mem_primeTupleSet_of_forall₂ {L : List (Finset ℕ)} {ps : List ℕ}
    (h : List.Forall₂ (fun p I => p ∈ I ∧ p.Prime) ps L) :
    ps ∈ primeTupleSet L ps.prod := by
  induction h with
  | nil => simp [primeTupleSet]
  | @cons p I tl rest hpI hrest ih =>
    simp only [primeTupleSet, List.prod_cons, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨p, Finset.mem_filter.mpr ⟨hpI.1, hpI.2, dvd_mul_right p tl.prod⟩, tl, ?_, rfl⟩
    simpa [Nat.mul_div_cancel_left tl.prod hpI.2.pos] using ih

private noncomputable def validOrderings (N : ℕ) : List ℕ → Finset ℕ → Finset (List ℕ)
  | [], S => if S = ∅ then {[]} else ∅
  | i :: rest, S =>
      (S.filter (fun p => ChenCore.binOf N p = i)).biUnion fun p =>
        (validOrderings N rest (S.erase p)).image (fun tl => p :: tl)

private lemma foldl_mul_range (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc j => acc * f j) 1 = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.prod_range_succ, ih]

private lemma occFact_eq_finset_prod (v : List ℕ) :
    ChenCore.occFact v = ∏ j ∈ Finset.range 9, Nat.factorial (v.count j) :=
  foldl_mul_range (fun j => Nat.factorial (v.count j)) 9

private lemma occFact_cons_clean {i : ℕ} (hi : i < 9) (rest : List ℕ) :
    ChenCore.occFact (i :: rest) = (rest.count i + 1) * ChenCore.occFact rest := by
  rw [occFact_eq_finset_prod, occFact_eq_finset_prod]
  have hmem : i ∈ Finset.range 9 := Finset.mem_range.mpr hi
  rw [← Finset.mul_prod_erase (Finset.range 9) (fun j => Nat.factorial ((i :: rest).count j)) hmem,
      ← Finset.mul_prod_erase (Finset.range 9) (fun j => Nat.factorial (rest.count j)) hmem]
  have heq_other :
      ∏ j ∈ (Finset.range 9).erase i, Nat.factorial ((i :: rest).count j) =
      ∏ j ∈ (Finset.range 9).erase i, Nat.factorial (rest.count j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Ne.symm hne]
  rw [heq_other, List.count_cons_self, Nat.factorial_succ, mul_assoc]

private lemma card_validOrderings (N : ℕ) :
    ∀ (v : List ℕ) (S : Finset ℕ),
      (∀ x ∈ v, x < 9) →
      S.card = v.length →
      (∀ j, (S.filter (fun p => ChenCore.binOf N p = j)).card = v.count j) →
      (validOrderings N v S).card = ChenCore.occFact v := by
  intro v
  induction v with
  | nil =>
    intro S _ hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    subst hS
    simp [validOrderings, ChenCore.occFact]
  | cons i rest ih =>
    intro S hv hcard hcnt
    have hi : i < 9 := hv i List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 9 := fun x hx => hv x (List.mem_cons_of_mem i hx)
    simp only [validOrderings]
    rw [Finset.card_biUnion]
    · have hinner : ∀ p ∈ S.filter (fun p => ChenCore.binOf N p = i),
          ((validOrderings N rest (S.erase p)).image (fun tl => p :: tl)).card =
            ChenCore.occFact rest := by
        intro p hp
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hpbin : ChenCore.binOf N p = i := (Finset.mem_filter.mp hp).2
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        refine ih (S.erase p) hrest ?_ ?_
        · rw [Finset.card_erase_of_mem hpS, hcard]
          simp
        · intro j
          by_cases hji : j = i
          · subst hji
            have hf : (S.erase p).filter (fun q => ChenCore.binOf N q = j) =
                (S.filter (fun q => ChenCore.binOf N q = j)).erase p := by
              ext q; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [hf, Finset.card_erase_of_mem hp, hcnt j, List.count_cons_self]
            omega
          · have hf : (S.erase p).filter (fun q => ChenCore.binOf N q = j) =
                S.filter (fun q => ChenCore.binOf N q = j) := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hqS⟩, hqb⟩; exact ⟨hqS, hqb⟩
              · rintro ⟨hqS, hqb⟩
                refine ⟨⟨?_, hqS⟩, hqb⟩
                intro hqp; subst hqp; exact hji (hqb.symm.trans hpbin)
            rw [hf, hcnt j, List.count_cons]
            have hne : (i == j) = false := beq_false_of_ne (Ne.symm hji)
            simp [hne]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcnt i,
        List.count_cons_self, occFact_cons_clean hi rest]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      rcases Finset.mem_image.mp hl₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private lemma validOrderings_spec (N : ℕ) :
    ∀ (v : List ℕ) (S : Finset ℕ) (ps : List ℕ),
      ps ∈ validOrderings N v S →
      ps.prod = ∏ q ∈ S, q ∧
      List.Forall₂ (fun p i => p ∈ S ∧ ChenCore.binOf N p = i) ps v := by
  intro v
  induction v with
  | nil =>
    intro S ps hps
    simp only [validOrderings] at hps
    split_ifs at hps with hS
    · subst hS
      have hnil : ps = [] := Finset.mem_singleton.mp hps
      subst hnil
      simp
    · simp at hps
  | cons i rest ih =>
    intro S ps hps
    simp only [validOrderings, Finset.mem_biUnion, Finset.mem_image] at hps
    rcases hps with ⟨p, hp, tl, htl, rfl⟩
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hpbin : ChenCore.binOf N p = i := (Finset.mem_filter.mp hp).2
    obtain ⟨hprod, hfa⟩ := ih (S.erase p) tl htl
    refine ⟨?_, List.Forall₂.cons ⟨hpS, hpbin⟩ (hfa.imp fun q j hqj =>
      ⟨Finset.mem_of_mem_erase hqj.1, hqj.2⟩)⟩
    rw [List.prod_cons, hprod, Finset.mul_prod_erase S (fun q => q) hpS]

private noncomputable def cellOf (N p : ℕ) : ℕ :=
  Nat.floor ((Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ))

private lemma cellOf_spec {N p i : ℕ} (hN : 2 ≤ N) (_hi : i < 9)
    (hlo : (N : ℝ) ^ ChenCore.cutR i ≤ (p : ℝ))
    (hhi : (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (i + 1)) :
    cellOf N p ∈ binCellRange (gridScale N) i ∧
      cellLoR N (cellOf N p) ≤ (p : ℝ) ∧
      (p : ℝ) < cellHiR N (cellOf N p) ∧
      p ∈ cellInterval N (cellOf N p) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hlo
  have hdiv_pos : (0 : ℝ) < (gridDiv N : ℝ) := by have := gridDiv_pos N; positivity
  have hx_lo : ChenCore.cutR i ≤ Real.log (p : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hlo
    rwa [Real.log_rpow hNpos] at h
  have hx_hi : Real.log (p : ℝ) / Real.log (N : ℝ) < ChenCore.cutR (i + 1) := by
    rw [div_lt_iff₀ hlogN]
    have h := Real.log_lt_log hp_pos hhi
    rwa [Real.log_rpow hNpos] at h
  have hcut_mul : ∀ k : ℕ, ChenCore.cutR k * (gridDiv N : ℝ) =
      ((ChenCore.cutsNat.getD k 1000 * gridScale N : ℕ) : ℝ) := by
    intro k
    unfold ChenCore.cutR ChenCore.cutRat gridDiv
    push_cast
    ring
  have hscale_lo : ((ChenCore.cutsNat.getD i 1000 * gridScale N : ℕ) : ℝ) ≤
      (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) := by
    rw [← hcut_mul i]
    exact mul_le_mul_of_nonneg_right hx_lo hdiv_pos.le
  have hscale_hi : (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) <
      ((ChenCore.cutsNat.getD (i + 1) 1000 * gridScale N : ℕ) : ℝ) := by
    rw [← hcut_mul (i + 1)]
    exact mul_lt_mul_of_pos_right hx_hi hdiv_pos
  have hmem_bin : cellOf N p ∈ binCellRange (gridScale N) i := by
    unfold cellOf binCellRange
    refine Finset.mem_Ico.mpr ⟨Nat.le_floor hscale_lo, ?_⟩
    exact (Nat.floor_lt (le_trans (Nat.cast_nonneg _) hscale_lo)).mpr hscale_hi
  have hfl_le : (cellOf N p : ℝ) ≤ (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) :=
    Nat.floor_le (le_trans (Nat.cast_nonneg _) hscale_lo)
  have hlt_fl : (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) < ((cellOf N p + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have he_lo : (cellOf N p : ℝ) * gridStep N ≤ Real.log (p : ℝ) / Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hfl_le (gridStep_pos N).le
    rwa [mul_assoc, gridDiv_mul_step N, mul_one] at h
  have he_hi : Real.log (p : ℝ) / Real.log (N : ℝ) < ((cellOf N p + 1 : ℕ) : ℝ) * gridStep N := by
    have h := mul_lt_mul_of_pos_right hlt_fl (gridStep_pos N)
    rwa [mul_assoc, gridDiv_mul_step N, mul_one] at h
  have hN_logp : (N : ℝ) ^ (Real.log (p : ℝ) / Real.log (N : ℝ)) = (p : ℝ) := by
    rw [Real.rpow_def_of_pos hNpos, mul_div_cancel₀ _ hlogN.ne', Real.exp_log hp_pos]
  have hp_lo : cellLoR N (cellOf N p) ≤ (p : ℝ) := by
    unfold cellLoR
    rw [← hN_logp]
    exact Real.rpow_le_rpow_of_exponent_le hN1.le he_lo
  have hp_hi : (p : ℝ) < cellHiR N (cellOf N p) := by
    unfold cellHiR
    rw [← hN_logp]
    exact Real.rpow_lt_rpow_of_exponent_lt hN1 he_hi
  have hmem_I : p ∈ cellInterval N (cellOf N p) := by
    unfold cellInterval cellM1 cellM2
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hp_hi.le⟩
    have hceil_pos : 1 ≤ Nat.ceil (cellLoR N (cellOf N p)) :=
      Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have hle0 : cellLoR N (cellOf N p) ≤ 0 := Nat.ceil_eq_zero.mp h0
        have hpos0 : 0 < cellLoR N (cellOf N p) := Real.rpow_pos_of_pos hNpos _
        linarith)
    have hceil_le : Nat.ceil (cellLoR N (cellOf N p)) ≤ p := Nat.ceil_le.mpr hp_lo
    omega
  exact ⟨hmem_bin, hp_lo, hp_hi, hmem_I⟩

lemma forall₂_exists_right {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) :
    ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hxy _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · rcases ih ha' with ⟨b, hb, hab⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- Covering inequality: every rough squarefree candidate `m` with `occVec N m ∈ allSwitchOccs`
receives switching weight at least `1`. -/
theorem one_le_switchWeight_of_roughSqfreeGe3 {N d a m : ℕ} (hN : 4 ≤ N)
    (hm : m ∈ ChenCore.roughSqfreeGe3Cand N d a)
    (hv : ChenCore.occVec N m ∈ ChenCore.allSwitchOccs) :
    1 ≤ switchWeight N (ChenCore.occVec N m) m := by
  set v := ChenCore.occVec N m
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  rcases Finset.mem_filter.mp hm with ⟨hmR, hsq, _⟩
  rcases Finset.mem_filter.mp hmR with ⟨hmsh, hrough⟩
  have hbd := ChenCore.shiftedCand_mem_bounds hN hmsh
  have hm0 : m ≠ 0 := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hperm : List.Perm v (m.primeFactors.toList.map (ChenCore.binOf N)) :=
    List.mergeSort_perm _ _
  have hcnt : ∀ j, (m.primeFactors.filter (fun p => ChenCore.binOf N p = j)).card = v.count j := by
    intro j
    rw [hperm.count_eq j]
    have h1 : (m.primeFactors.toList.map (ChenCore.binOf N)).count j =
        (m.primeFactors.toList.filter (fun p => ChenCore.binOf N p == j)).length := by
      clear hperm hv hmem hm hmR hmsh hrough hbd hsq
      induction m.primeFactors.toList with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.count_cons, List.filter_cons]
        by_cases h : ChenCore.binOf N p = j
        · simp [h, ih]
        · have hb : (ChenCore.binOf N p == j) = false := beq_false_of_ne h
          simp [hb, ih]
    rw [h1]
    have hnodup : (m.primeFactors.toList.filter (fun p => ChenCore.binOf N p == j)).Nodup :=
      (Finset.nodup_toList _).filter _
    have hto : (m.primeFactors.toList.filter (fun p => ChenCore.binOf N p == j)).toFinset =
        m.primeFactors.filter (fun p => ChenCore.binOf N p = j) := by
      ext p
      simp
    rw [← hto, List.toFinset_card_of_nodup hnodup]
  have hcard_ord : (validOrderings N v m.primeFactors).card = ChenCore.occFact v :=
    card_validOrderings N v m.primeFactors hmem.2.2.1 (ChenCore.occVec_length N m).symm hcnt
  let target := (switchBoxes N v).sigma fun r => primeTupleSet (r.map (cellInterval N)) m
  have hcard_le : (validOrderings N v m.primeFactors).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun ps => ⟨ps.map (cellOf N), ps⟩) ?_ ?_
    · intro ps hps
      obtain ⟨hprod_ps, hfa⟩ := validOrderings_spec N v m.primeFactors ps hps
      have hprod_m : ps.prod = m := hprod_ps.trans (prod_primeFactors_eq_self_of_sqfree hm0 hsq)
      have hfa_cell : List.Forall₂ (fun p i =>
          cellOf N p ∈ binCellRange (gridScale N) i ∧
          cellLoR N (cellOf N p) ≤ (p : ℝ) ∧
          p ∈ cellInterval N (cellOf N p) ∧ p.Prime) ps v := by
        refine hfa.imp fun p i hpi => ?_
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpi.1
        have hple : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpi.1)
        have hplt : (p : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_le_of_lt hple hbd.2.2)
        have hbin := binOf_spec_of_bounds (by omega) (hrough p hpi.1) hplt
        rw [hpi.2] at hbin
        have hc := cellOf_spec (by omega) hbin.1 hbin.2.1 hbin.2.2
        exact ⟨hc.1, hc.2.1, hc.2.2.2, hpP⟩
      have hraw : ps.map (cellOf N) ∈ rawBoxGrid (gridScale N) v := by
        rw [rawBoxGrid_forall₂_binCellRange, List.forall₂_map_left_iff]
        exact hfa_cell.imp fun _ _ h => h.1
      have hsum_budget : (ps.map (cellOf N)).sum ≤ gridDiv N - 1 := by
        have hlo_prod : (N : ℝ) ^ (((ps.map (cellOf N)).sum : ℝ) * gridStep N) ≤ (ps.prod : ℝ) := by
          have h1 : ∀ l : List ℕ,
              (∀ p ∈ l, cellLoR N (cellOf N p) ≤ (p : ℝ)) →
              (N : ℝ) ^ (((l.map (cellOf N)).sum : ℝ) * gridStep N) ≤ (l.prod : ℝ) := by
            intro l hl
            induction l with
            | nil => simp
            | cons p tl ihl =>
              simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_add, Nat.cast_mul, add_mul]
              rw [Real.rpow_add hNpos]
              exact mul_le_mul (hl p List.mem_cons_self)
                (ihl fun q hq => hl q (List.mem_cons_of_mem p hq))
                (Real.rpow_nonneg hNpos.le _) (by positivity)
          refine h1 ps fun p hp => ?_
          obtain ⟨i, _, hpi⟩ := forall₂_exists_right hfa_cell hp
          exact hpi.2.1
        rw [hprod_m] at hlo_prod
        have hmN : (m : ℝ) < (N : ℝ) := by exact_mod_cast hbd.2.2
        have hexp_lt : ((ps.map (cellOf N)).sum : ℝ) * gridStep N < 1 := by
          by_contra hge
          push Not at hge
          have : (N : ℝ) ≤ (N : ℝ) ^ (((ps.map (cellOf N)).sum : ℝ) * gridStep N) := by
            conv_lhs => rw [← Real.rpow_one (N : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hN1.le hge
          linarith
        have hlt_div : ((ps.map (cellOf N)).sum : ℝ) < (gridDiv N : ℝ) := by
          unfold gridStep at hexp_lt
          have hdp : (0 : ℝ) < (gridDiv N : ℝ) := by have := gridDiv_pos N; positivity
          rw [mul_one_div, div_lt_one hdp] at hexp_lt
          exact hexp_lt
        have hlt_nat : (ps.map (cellOf N)).sum < gridDiv N := by exact_mod_cast hlt_div
        omega
      have hmem_box : ps.map (cellOf N) ∈ switchBoxes N v :=
        Finset.mem_filter.mpr ⟨hraw, hsum_budget⟩
      have hmem_tup : ps ∈ primeTupleSet ((ps.map (cellOf N)).map (cellInterval N)) m := by
        rw [← hprod_m]
        refine mem_primeTupleSet_of_forall₂ ?_
        rw [List.map_map, List.forall₂_map_right_iff]
        have hself : ∀ l : List ℕ,
            (∀ p ∈ l, p ∈ cellInterval N (cellOf N p) ∧ p.Prime) →
            List.Forall₂ (fun p q => p ∈ cellInterval N (cellOf N q) ∧ p.Prime) l l := by
          intro l hl
          induction l with
          | nil => exact List.Forall₂.nil
          | cons p tl ihl =>
            exact List.Forall₂.cons (hl p List.mem_cons_self)
              (ihl fun q hq => hl q (List.mem_cons_of_mem p hq))
        refine hself ps fun p hp => ?_
        obtain ⟨i, _, hpi⟩ := forall₂_exists_right hfa_cell hp
        exact hpi.2.2
      exact Finset.mem_sigma.mpr ⟨hmem_box, hmem_tup⟩
    · intro ps₁ _ ps₂ _ heq
      exact congrArg Sigma.snd heq
  have htarget_card : target.card = ∑ r ∈ switchBoxes N v, countPrimeTuples (r.map (cellInterval N)) m := by
    dsimp [target]
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun r _ => card_primeTupleSet _ m
  have hnat : ChenCore.occFact v ≤ ∑ r ∈ switchBoxes N v, countPrimeTuples (r.map (cellInterval N)) m := by
    linarith [hcard_ord, hcard_le, htarget_card]
  have hfact_pos : (0 : ℝ) < (ChenCore.occFact v : ℝ) := by exact_mod_cast ChenCore.occFact_pos v
  unfold switchWeight boxWeight
  rw [one_le_div hfact_pos]
  exact_mod_cast hnat

/-- Pointwise covering inequality for the combined positive-weight switching function. -/
theorem max_weightW_le_totalSwitchWeight {N d a m : ℕ} (hN : 4 ≤ N)
    (hm : m ∈ ChenCore.roughSqfreeGe3Cand N d a)
    (hv : ChenCore.occVec N m ∈ ChenCore.allSwitchOccs) :
    max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤ totalSwitchWeight N m := by
  set v := ChenCore.occVec N m
  by_cases hpos : 0 < ChenCore.weightMilli v
  · have hWpos : 0 < ChenCore.weightW v := by
      unfold ChenCore.weightW
      have : (0 : ℝ) < (ChenCore.weightMilli v : ℝ) := by exact_mod_cast hpos
      positivity
    rw [max_eq_left hWpos.le]
    have hv_pos : v ∈ posSwitchOccs := List.mem_filter.mpr ⟨hv, decide_eq_true hpos⟩
    have h1 : ChenCore.weightW v ≤ ChenCore.weightW v * switchWeight N v m := by
      have hsw := one_le_switchWeight_of_roughSqfreeGe3 hN hm hv
      nlinarith
    have hmem_map : ChenCore.weightW v * switchWeight N v m ∈
        posSwitchOccs.map (fun u => ChenCore.weightW u * switchWeight N u m) :=
      List.mem_map.mpr ⟨v, hv_pos, rfl⟩
    have hnn : ∀ x ∈ posSwitchOccs.map (fun u => ChenCore.weightW u * switchWeight N u m), 0 ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      exact mul_nonneg (posSwitchOccs_weightW_pos hu).le (switchWeight_nonneg N u m)
    exact h1.trans (List.single_le_sum hnn _ hmem_map)
  · have hWle : ChenCore.weightW v ≤ 0 := by
      unfold ChenCore.weightW
      have hle : ChenCore.weightMilli v ≤ 0 := not_lt.mp hpos
      have hR : (ChenCore.weightMilli v : ℝ) ≤ 0 := by exact_mod_cast hle
      linarith
    rw [max_eq_right hWle]
    exact totalSwitchWeight_nonneg N m

/-! ### 6. AP error decomposition and Bombieri-Vinogradov sum over all switching boxes -/

theorem abs_switchWeight_ap_sub_coprime_le {N : ℕ} {v : List ℕ}
    (hv : v ∈ ChenCore.allSwitchOccs) {q c : ℕ} (hc : c < q) (hcop : Nat.Coprime c q) :
    |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight N v m else 0)
      - switchBoxCoprimeMass N v q / (q.totient : ℝ)| ≤
      switchBoxError N v q := by
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  have hfact_pos : (0 : ℝ) < (ChenCore.occFact v : ℝ) := by exact_mod_cast ChenCore.occFact_pos v
  have hrew :
      (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight N v m else 0) -
        switchBoxCoprimeMass N v q / (q.totient : ℝ) =
      (∑ r ∈ switchBoxes N v,
        ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then boxWeight N r m else 0) -
          (1 / (q.totient : ℝ)) *
            (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then boxWeight N r m else 0))) /
        (ChenCore.occFact v : ℝ) := by
    unfold switchBoxCoprimeMass switchWeight
    have h1 : (∑ m ∈ Finset.Icc 1 (2 * N),
        if Nat.mod m q = c then (∑ r ∈ switchBoxes N v, boxWeight N r m) / (ChenCore.occFact v : ℝ) else 0) =
        (∑ r ∈ switchBoxes N v, ∑ m ∈ Finset.Icc 1 (2 * N),
          if Nat.mod m q = c then boxWeight N r m else 0) / (ChenCore.occFact v : ℝ) := by
      have ha : (∑ m ∈ Finset.Icc 1 (2 * N),
          if Nat.mod m q = c then (∑ r ∈ switchBoxes N v, boxWeight N r m) / (ChenCore.occFact v : ℝ) else 0) =
          ∑ m ∈ Finset.Icc 1 (2 * N),
            (if Nat.mod m q = c then ∑ r ∈ switchBoxes N v, boxWeight N r m else 0) /
              (ChenCore.occFact v : ℝ) := by
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
      rw [ha, ← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    have h2 : (∑ m ∈ Finset.Icc 1 (2 * N),
        if Nat.Coprime m q then (∑ r ∈ switchBoxes N v, boxWeight N r m) / (ChenCore.occFact v : ℝ) else 0) /
        (q.totient : ℝ) =
        (∑ r ∈ switchBoxes N v, (1 / (q.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then boxWeight N r m else 0) /
        (ChenCore.occFact v : ℝ) := by
      have h2a : (∑ m ∈ Finset.Icc 1 (2 * N),
          if Nat.Coprime m q then (∑ r ∈ switchBoxes N v, boxWeight N r m) / (ChenCore.occFact v : ℝ) else 0) =
          (∑ r ∈ switchBoxes N v, ∑ m ∈ Finset.Icc 1 (2 * N),
            if Nat.Coprime m q then boxWeight N r m else 0) / (ChenCore.occFact v : ℝ) := by
        have ha : (∑ m ∈ Finset.Icc 1 (2 * N),
            if Nat.Coprime m q then (∑ r ∈ switchBoxes N v, boxWeight N r m) / (ChenCore.occFact v : ℝ) else 0) =
            ∑ m ∈ Finset.Icc 1 (2 * N),
              (if Nat.Coprime m q then ∑ r ∈ switchBoxes N v, boxWeight N r m else 0) /
                (ChenCore.occFact v : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
        rw [ha, ← Finset.sum_div]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
      rw [h2a, div_right_comm, ← Finset.mul_sum, one_div, inv_mul_eq_div]
    rw [h1, h2, ← sub_div, Finset.sum_sub_distrib]
  rw [hrew, abs_div, abs_of_pos hfact_pos]
  unfold switchBoxError
  refine div_le_div_of_nonneg_right ?_ hfact_pos.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  have hrlen : r.length = v.length := rawBoxGrid_length (Finset.mem_filter.mp hr).1
  cases r with
  | nil => simp at hrlen; omega
  | cons j₀ tail =>
    have hU_tail : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u)
        (tail.map (cellInterval N)) (tail.map (cellM2 N)) := by
      clear hr hrlen hv hmem
      induction tail with
      | nil => exact List.Forall₂.nil
      | cons j tl ih => exact List.Forall₂.cons (fun p hp => (Finset.mem_Ioc.mp hp).2) ih
    have hU_full : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u)
        ((j₀ :: tail).map (cellInterval N)) ((j₀ :: tail).map (cellM2 N)) :=
      List.Forall₂.cons (fun p hp => (Finset.mem_Ioc.mp hp).2) hU_tail
    let M := cellM2 N j₀
    let K := (tail.map (cellM2 N)).prod
    have hMK : M * K ≤ 2 * N := by
      simpa [M, K, List.map_cons, List.prod_cons] using box_prod_cellM2_le_two_mul N hv hr
    have hsum_restrict : ∀ f : ℕ → ℝ,
        ∑ m ∈ Finset.Icc 1 (2 * N), f m * boxWeight N (j₀ :: tail) m =
        ∑ p ∈ (cellInterval N j₀).filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          f (p * n) * (countPrimeTuples (tail.map (cellInterval N)) n : ℝ) := by
      intro f
      have h1 : ∑ m ∈ Finset.Icc 1 (2 * N), f m * boxWeight N (j₀ :: tail) m =
          ∑ m ∈ Finset.Icc 1 (M * K), f m * (countPrimeTuples ((j₀ :: tail).map (cellInterval N)) m : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hMK) fun m hm hnot => ?_
        have hgt : ((j₀ :: tail).map (cellM2 N)).prod < m := by
          simp only [Finset.mem_Icc, not_and, not_le] at hnot
          have hm1 := (Finset.mem_Icc.mp hm).1
          simpa [M, K, List.map_cons, List.prod_cons] using hnot hm1
        rw [countPrimeTuples_eq_zero_of_gt hU_full hgt]
        simp
      rw [h1]
      exact sum_countPrimeTuples_mul (cellInterval N j₀) (tail.map (cellInterval N))
        (fun p hp => (Finset.mem_Ioc.mp hp).2)
        (fun n hn => countPrimeTuples_eq_zero_of_gt hU_tail hn) f
    have hL : (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then boxWeight N (j₀ :: tail) m else 0) =
        ∑ p ∈ (cellInterval N j₀).filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.mod (p * n) q = c then (countPrimeTuples (tail.map (cellInterval N)) n : ℝ) else 0 := by
      have h := hsum_restrict (fun m => if Nat.mod m q = c then 1 else 0)
      simpa only [ite_mul, one_mul, zero_mul] using h
    have hR : (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then boxWeight N (j₀ :: tail) m else 0) =
        ∑ p ∈ (cellInterval N j₀).filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.Coprime (p * n) q then (countPrimeTuples (tail.map (cellInterval N)) n : ℝ) else 0 := by
      have h := hsum_restrict (fun m => if Nat.Coprime m q then 1 else 0)
      simpa only [ite_mul, one_mul, zero_mul] using h
    rw [hL, hR]
    unfold boxConvError
    exact ConvBV.abs_conv_sub_main_le_convAPError (cellInterval N j₀) K
      (fun n => (countPrimeTuples (tail.map (cellInterval N)) n : ℝ)) hc hcop

theorem abs_totalSwitchWeight_ap_sub_coprime_le {N q c : ℕ}
    (hc : c < q) (hcop : Nat.Coprime c q) :
    |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight N m else 0)
      - totalSwitchCoprimeMass N q / (q.totient : ℝ)| ≤
      switchBoxErrorSum N q := by
  have hrew :
      (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight N m else 0) -
        totalSwitchCoprimeMass N q / (q.totient : ℝ) =
      (posSwitchOccs.map (fun v => ChenCore.weightW v *
        ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight N v m else 0) -
          switchBoxCoprimeMass N v q / (q.totient : ℝ)))).sum := by
    unfold totalSwitchCoprimeMass totalSwitchWeight
    have hswap : ∀ (L : List (List ℕ)) (P : ℕ → Prop) [DecidablePred P],
        (∑ m ∈ Finset.Icc 1 (2 * N), if P m then
          (L.map (fun v => ChenCore.weightW v * switchWeight N v m)).sum else 0) =
        (L.map (fun v => ChenCore.weightW v *
          ∑ m ∈ Finset.Icc 1 (2 * N), if P m then switchWeight N v m else 0)).sum := by
      intro L P _
      induction L with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hsplit : (∑ m ∈ Finset.Icc 1 (2 * N), if P m then
            ChenCore.weightW v * switchWeight N v m +
              (vs.map (fun u => ChenCore.weightW u * switchWeight N u m)).sum else 0) =
            (∑ m ∈ Finset.Icc 1 (2 * N), if P m then ChenCore.weightW v * switchWeight N v m else 0) +
            (∑ m ∈ Finset.Icc 1 (2 * N), if P m then
              (vs.map (fun u => ChenCore.weightW u * switchWeight N u m)).sum else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
        rw [hsplit, ih]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hswap posSwitchOccs (fun m => Nat.mod m q = c), hswap posSwitchOccs (fun m => Nat.Coprime m q)]
    have hsub_list : ∀ L : List (List ℕ),
        (L.map (fun v => ChenCore.weightW v *
          ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight N v m else 0)).sum -
        (L.map (fun v => ChenCore.weightW v *
          ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then switchWeight N v m else 0)).sum /
          (q.totient : ℝ) =
        (L.map (fun v => ChenCore.weightW v *
          ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight N v m else 0) -
            switchBoxCoprimeMass N v q / (q.totient : ℝ)))).sum := by
      intro L
      induction L with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [add_div, ← ih]
        unfold switchBoxCoprimeMass
        ring
    exact hsub_list posSwitchOccs
  rw [hrew]
  unfold switchBoxErrorSum
  have hlist_abs : ∀ (l : List (List ℕ)), (∀ v ∈ l, v ∈ posSwitchOccs) →
      |(l.map (fun v => ChenCore.weightW v *
        ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight N v m else 0) -
          switchBoxCoprimeMass N v q / (q.totient : ℝ)))).sum| ≤
      (l.map (fun v => ChenCore.weightW v * switchBoxError N v q)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hv := hl v List.mem_cons_self
      have hW := posSwitchOccs_weightW_pos hv
      have h1 := abs_switchWeight_ap_sub_coprime_le (N := N) (posSwitchOccs_mem_allSwitchOccs hv) hc hcop
      have h2 := ih fun u hu => hl u (List.mem_cons_of_mem v hu)
      have htri := abs_add_le
        (ChenCore.weightW v *
          ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight N v m else 0) -
            switchBoxCoprimeMass N v q / (q.totient : ℝ)))
        ((vs.map (fun u => ChenCore.weightW u *
          ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight N u m else 0) -
            switchBoxCoprimeMass N u q / (q.totient : ℝ)))).sum)
      rw [abs_mul, abs_of_pos hW] at htri
      have hmul := mul_le_mul_of_nonneg_left h1 hW.le
      linarith only [htri, hmul, h2]
  exact hlist_abs posSwitchOccs fun _ h => h

/-! ### 7. Shared box helpers and weighted convolution BV over all switching boxes -/

lemma switchBoxes_card_le_of_log_ge_one {N : ℕ} {v : List ℕ}
    (hv : v ∈ ChenCore.allSwitchOccs) (hlog : 1 ≤ Real.log (N : ℝ)) :
    ((switchBoxes N v).card : ℝ) ≤ (2000 : ℝ) ^ 15 * (Real.log (N : ℝ)) ^ (15 * (gridB + 1)) := by
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  have hcard_nat : (switchBoxes N v).card ≤ (gridDiv N) ^ v.length := by
    unfold switchBoxes switchBoxesBudget gridDiv
    exact (Finset.card_filter_le _ _).trans (card_rawBoxGrid_le (gridScale N) v hmem.2.2.1)
  have hdiv_le : (gridDiv N : ℝ) ≤ 2000 * (Real.log (N : ℝ)) ^ (gridB + 1) := by
    unfold gridDiv; push_cast
    linarith [gridScale_le_two_mul_log_pow hlog]
  have hbase_ge1 : (1 : ℝ) ≤ 2000 * (Real.log (N : ℝ)) ^ (gridB + 1) := by
    have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (gridB + 1) := one_le_pow₀ hlog
    linarith
  calc ((switchBoxes N v).card : ℝ)
      ≤ (gridDiv N : ℝ) ^ v.length := by exact_mod_cast hcard_nat
    _ ≤ (2000 * (Real.log (N : ℝ)) ^ (gridB + 1)) ^ v.length :=
        pow_le_pow_left₀ (by positivity) hdiv_le _
    _ ≤ (2000 * (Real.log (N : ℝ)) ^ (gridB + 1)) ^ 15 :=
        pow_le_pow_right₀ hbase_ge1 hmem.2.1
    _ = (2000 : ℝ) ^ 15 * (Real.log (N : ℝ)) ^ (15 * (gridB + 1)) := by
        rw [mul_pow, ← pow_mul, mul_comm (gridB + 1) 15]

lemma list_prod_cellM2_le {N : ℕ} (hN : 1 ≤ N) (l : List ℕ) :
    ((l.map (cellM2 N)).prod : ℝ) ≤
      (N : ℝ) ^ (((l.sum + l.length : ℕ) : ℝ) * gridStep N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Nat.cast_list_prod, List.map_map]
  induction l with
  | nil => simp
  | cons a t iht =>
    simp only [List.map_cons, List.prod_cons, Function.comp_apply, List.sum_cons, List.length_cons]
    have ha : (cellM2 N a : ℝ) ≤ cellHiR N a := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
    have hmul := mul_le_mul ha iht
      (List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
        exact Nat.cast_nonneg _)
      (Real.rpow_nonneg hNpos.le _)
    refine hmul.trans_eq ?_
    unfold cellHiR
    rw [← Real.rpow_add hNpos]
    congr 1; push_cast; ring

lemma box_coord_ge_t0 {N : ℕ} {v r : List ℕ}
    (hv : v ∈ ChenCore.allSwitchOccs) (hr : r ∈ switchBoxes N v)
    {j : ℕ} (hj : j ∈ r) :
    ChenCore.t0 ≤ (j : ℝ) * gridStep N := by
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  have hfa : List.Forall₂ (fun x i => x ∈ binCellRange (gridScale N) i) r v :=
    rawBoxGrid_forall₂_binCellRange.mp (Finset.mem_filter.mp hr).1
  obtain ⟨i, hi_mem, hji⟩ := forall₂_exists_right hfa hj
  have hi9 : i < 9 := hmem.2.2.1 i hi_mem
  have hlo := (Finset.mem_Ico.mp hji).1
  have hcut : 63 ≤ ChenCore.cutsNat.getD i 1000 := by interval_cases i <;> decide
  have hj63 : 63 * gridScale N ≤ j := (Nat.mul_le_mul_right _ hcut).trans hlo
  unfold ChenCore.t0 gridStep gridDiv
  have hjR : (63 : ℝ) * (gridScale N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj63
  push_cast
  rw [mul_one_div, le_div_iff₀ (by have := gridScale_pos N; positivity)]
  linarith

private lemma list_prod_pos_of_pos {f : ℕ → ℕ} {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ f x) :
    1 ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (hl a List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

private lemma box_admissible_bounds :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ v ∈ ChenCore.allSwitchOccs, ∀ j₀ : ℕ, ∀ tail : List ℕ,
        j₀ :: tail ∈ switchBoxes N v →
        let η : ℝ := ChenCore.t0 / 2
        let M₁ := cellM1 N j₀
        let M₂ := cellM2 N j₀
        let K := (tail.map (cellM2 N)).prod
        (M₁ = 0 ∨ (N : ℝ) ^ η ≤ (M₁ : ℝ)) ∧
        (N : ℝ) ^ η ≤ (M₂ : ℝ) ∧
        (M₂ : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η) ∧
        (N : ℝ) ^ η ≤ (K : ℝ) ∧
        (K : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η) ∧
        (M₂ : ℝ) * (K : ℝ) ≤ 2 * (N : ℝ) ∧
        (∀ n ∈ Finset.Icc 1 K,
          |(countPrimeTuples (tail.map (cellInterval N)) n : ℝ)| ≤ (Nat.factorial 14 : ℝ)) := by
  have hη : (0 : ℝ) < ChenCore.t0 / 2 := by unfold ChenCore.t0; norm_num
  have hN_cast : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hpow : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ≤ (N : ℝ) ^ (ChenCore.t0 / 2) :=
    ((tendsto_rpow_atTop hη).comp hN_cast).eventually_ge_atTop 2
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 2)), hpow] with N hNe hNpow
  intro v hv j₀ tail hr
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  have hNeR : Real.exp 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) :=
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans hNeR
  have hN1_nat : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hrraw : j₀ :: tail ∈ rawBoxGrid (gridScale N) v := (Finset.mem_filter.mp hr).1
  have hrsum : (j₀ :: tail).sum ≤ gridDiv N - 1 := (Finset.mem_filter.mp hr).2
  have hlen : (j₀ :: tail).length = v.length := rawBoxGrid_length hrraw
  have htail_len2 : 2 ≤ tail.length := by simp at hlen; omega
  have htail_len14 : tail.length ≤ 14 := by simp at hlen; omega
  have hstep_le : gridStep N ≤ ChenCore.t0 / 30 := by
    unfold gridStep gridDiv ChenCore.t0
    have hM : (1 : ℝ) ≤ (gridScale N : ℝ) := by exact_mod_cast gridScale_pos N
    push_cast
    rw [one_div_le (by positivity) (by norm_num)]
    linarith
  have hj_ge_t0 : ∀ j ∈ j₀ :: tail, ChenCore.t0 ≤ (j : ℝ) * gridStep N :=
    fun j hj => box_coord_ge_t0 hv hr hj
  have hM1_ge : ∀ j ∈ j₀ :: tail, (N : ℝ) ^ (ChenCore.t0 / 2) ≤ (cellM1 N j : ℝ) := by
    intro j hj
    have hlo : (N : ℝ) ^ ChenCore.t0 ≤ cellLoR N j :=
      Real.rpow_le_rpow_of_exponent_le hN1 (hj_ge_t0 j hj)
    have hsq : (N : ℝ) ^ ChenCore.t0 = (N : ℝ) ^ (ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have h2 : (N : ℝ) ^ (ChenCore.t0 / 2) + 1 ≤ cellLoR N j := by nlinarith
    have hceil_ge : (N : ℝ) ^ (ChenCore.t0 / 2) + 1 ≤ (Nat.ceil (cellLoR N j) : ℝ) :=
      h2.trans (Nat.le_ceil _)
    have hceil1 : 1 ≤ Nat.ceil (cellLoR N j) := by
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (Nat.ceil (cellLoR N j) : ℝ))
    unfold cellM1
    rw [Nat.cast_sub hceil1, Nat.cast_one]
    linarith
  have hM1_le_M2 : ∀ j ∈ j₀ :: tail, cellM1 N j ≤ cellM2 N j := by
    intro j _
    have hlo_pos : 0 < cellLoR N j := Real.rpow_pos_of_pos hNpos _
    have hlt : cellLoR N j < cellHiR N j := by
      unfold cellLoR cellHiR
      refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
      have hstep := gridStep_pos N; push_cast; linarith
    have hceil_pos : 1 ≤ Nat.ceil (cellLoR N j) := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
    have hsub_lt : ((Nat.ceil (cellLoR N j) - 1 : ℕ) : ℝ) < cellLoR N j := by
      by_contra hge; push Not at hge
      have := Nat.ceil_le.mpr hge; omega
    exact Nat.le_floor (hsub_lt.trans hlt).le
  have hM2_ge : ∀ j ∈ j₀ :: tail, (N : ℝ) ^ (ChenCore.t0 / 2) ≤ (cellM2 N j : ℝ) := fun j hj =>
    (hM1_ge j hj).trans (by exact_mod_cast hM1_le_M2 j hj)
  have hsum_tail_ge : (tail.length : ℝ) * ChenCore.t0 ≤ (tail.sum : ℝ) * gridStep N := by
    have haux : ∀ l : List ℕ, (∀ j ∈ l, ChenCore.t0 ≤ (j : ℝ) * gridStep N) →
        (l.length : ℝ) * ChenCore.t0 ≤ (l.sum : ℝ) * gridStep N := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ihl =>
        simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [hl a List.mem_cons_self, ihl fun x hx => hl x (List.mem_cons_of_mem a hx)]
    exact haux tail fun j hj => hj_ge_t0 j (List.mem_cons_of_mem j₀ hj)
  have hrsum_le1 : ((j₀ :: tail).sum : ℝ) * gridStep N ≤ 1 := by
    have h1 : ((j₀ :: tail).sum : ℝ) ≤ (gridDiv N : ℝ) := by
      have := gridDiv_pos N; exact_mod_cast (by omega : (j₀ :: tail).sum ≤ gridDiv N)
    calc ((j₀ :: tail).sum : ℝ) * gridStep N
        ≤ (gridDiv N : ℝ) * gridStep N := mul_le_mul_of_nonneg_right h1 (gridStep_pos N).le
      _ = 1 := gridDiv_mul_step N
  have hM2_le : (cellM2 N j₀ : ℝ) ≤ 2 * (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
    have hexp : (((j₀ + 1 : ℕ) : ℝ) * gridStep N) ≤ 1 - ChenCore.t0 / 2 := by
      simp only [List.sum_cons, Nat.cast_add, add_mul] at hrsum_le1
      have h2t : 2 * ChenCore.t0 ≤ (tail.sum : ℝ) * gridStep N := by
        have htlR : (2 : ℝ) ≤ (tail.length : ℝ) := by exact_mod_cast htail_len2
        have ht0 : (0 : ℝ) < ChenCore.t0 := by unfold ChenCore.t0; norm_num
        nlinarith
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
    have h1 : (cellM2 N j₀ : ℝ) ≤ cellHiR N j₀ := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
    have h2 : cellHiR N j₀ ≤ (N : ℝ) ^ (1 - ChenCore.t0 / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN1 hexp
    have h3 : 0 ≤ (N : ℝ) ^ (1 - ChenCore.t0 / 2) := Real.rpow_nonneg hNpos.le _
    linarith
  have hK_ge : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ ((tail.map (cellM2 N)).prod : ℝ) := by
    cases tail with
    | nil => simp at htail_len2
    | cons j₁ tl =>
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      have h1 : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ (cellM2 N j₁ : ℝ) :=
        hM2_ge j₁ (List.mem_cons_of_mem j₀ List.mem_cons_self)
      have hprod1 : 1 ≤ (tl.map (cellM2 N)).prod := list_prod_pos_of_pos fun j hj => by
        have := hM2_ge j (List.mem_cons_of_mem j₀ (List.mem_cons_of_mem j₁ hj))
        exact_mod_cast (by linarith : (1 : ℝ) ≤ (cellM2 N j : ℝ))
      have h2 : (1 : ℝ) ≤ ((tl.map (cellM2 N)).prod : ℝ) := by exact_mod_cast hprod1
      nlinarith
  have hK_le : ((tail.map (cellM2 N)).prod : ℝ) ≤ 2 * (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
    have hexp : (((tail.sum + tail.length : ℕ) : ℝ) * gridStep N) ≤ 1 - ChenCore.t0 / 2 := by
      simp only [List.sum_cons, Nat.cast_add, add_mul] at hrsum_le1
      have hj0 := hj_ge_t0 j₀ List.mem_cons_self
      have htl14 : (tail.length : ℝ) ≤ 14 := by exact_mod_cast htail_len14
      have hstep_pos := gridStep_pos N
      rw [Nat.cast_add, add_mul]; nlinarith
    have h2 : (N : ℝ) ^ (((tail.sum + tail.length : ℕ) : ℝ) * gridStep N) ≤
        (N : ℝ) ^ (1 - ChenCore.t0 / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN1 hexp
    have h3 : 0 ≤ (N : ℝ) ^ (1 - ChenCore.t0 / 2) := Real.rpow_nonneg hNpos.le _
    linarith [list_prod_cellM2_le hN1_nat tail]
  have hMK : (cellM2 N j₀ : ℝ) * ((tail.map (cellM2 N)).prod : ℝ) ≤ 2 * (N : ℝ) := by
    have hnat := box_prod_cellM2_le_two_mul N hv hr
    simp only [List.map_cons, List.prod_cons] at hnat
    exact_mod_cast hnat
  have hb_le : ∀ n ∈ Finset.Icc 1 (tail.map (cellM2 N)).prod,
      |(countPrimeTuples (tail.map (cellInterval N)) n : ℝ)| ≤ (Nat.factorial 14 : ℝ) := by
    intro n _
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 := countPrimeTuples_le_factorial (tail.map (cellInterval N)) n
    rw [List.length_map] at h1
    exact_mod_cast (h1.trans (Nat.factorial_le htail_len14))
  exact ⟨Or.inr (hM1_ge j₀ List.mem_cons_self), hM2_ge j₀ List.mem_cons_self,
    hM2_le, hK_ge, hK_le, hMK, hb_le⟩

/-- Weighted Bombieri-Vinogradov sum over all switching boxes for a single occupancy `v`. -/
theorem switch_box_conv_bv_sum_occ (v : List ℕ) (hv : v ∈ ChenCore.allSwitchOccs)
    (σ : ℝ) (hσ : σ < 1 / 2) (j : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
        ((q.divisors.card : ℝ) ^ j) * switchBoxError N v q ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  let A_box : ℝ := A + (15 * (gridB + 1) : ℕ)
  have hA_box : 0 < A_box := by dsimp [A_box]; positivity
  have hη : (0 : ℝ) < ChenCore.t0 / 2 := by unfold ChenCore.t0; norm_num
  obtain ⟨C_bv, hCbv, hBV⟩ := ConvBV.rectangular_conv_bv
    (ChenCore.t0 / 2) σ 2 (Nat.factorial 14 : ℝ) hη hσ (by norm_num) (by positivity) j A_box hA_box
  obtain ⟨C_v, hCv, hcnt⟩ := switch_box_count_polylog v hv
  refine ⟨C_v * C_bv, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 1)),
    box_admissible_bounds, hBV, hcnt] with N hNe hadm hBVN hcntN
  have hNeR : Real.exp 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hNeR
    rw [Real.log_exp] at h; linarith
  have hfact_ge1 : (1 : ℝ) ≤ (ChenCore.occFact v : ℝ) := by exact_mod_cast ChenCore.occFact_pos v
  have hswap :
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊, ((q.divisors.card : ℝ) ^ j) * switchBoxError N v q ≤
      ∑ r ∈ switchBoxes N v, ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
        ((q.divisors.card : ℝ) ^ j) * boxConvError N r q := by
    unfold switchBoxError
    have h1 : ∀ q, ((q.divisors.card : ℝ) ^ j) *
        ((∑ r ∈ switchBoxes N v, boxConvError N r q) / (ChenCore.occFact v : ℝ)) ≤
        ∑ r ∈ switchBoxes N v, ((q.divisors.card : ℝ) ^ j) * boxConvError N r q := by
      intro q
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_self (Finset.sum_nonneg fun _ _ => boxConvError_nonneg N _ q) hfact_ge1
    exact (Finset.sum_le_sum fun q _ => h1 q).trans_eq Finset.sum_comm
  have hper_box : ∀ r ∈ switchBoxes N v,
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊, ((q.divisors.card : ℝ) ^ j) * boxConvError N r q ≤
      C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_box) := by
    intro r hr
    have hrlen : r.length = v.length := rawBoxGrid_length (Finset.mem_filter.mp hr).1
    cases r with
    | nil => simp at hrlen; omega
    | cons j₀ tail =>
      obtain ⟨hM1, hM2_ge, hM2_le, hK_ge, hK_le, hMK, hb⟩ := hadm v hv j₀ tail hr
      exact hBVN (cellM1 N j₀) (cellM2 N j₀) (cellM2 N j₀) ((tail.map (cellM2 N)).prod)
        (fun n => (countPrimeTuples (tail.map (cellInterval N)) n : ℝ))
        le_rfl hM1 hM2_ge hM2_le hK_ge hK_le hMK hb
  calc ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊, ((q.divisors.card : ℝ) ^ j) * switchBoxError N v q
      ≤ ∑ r ∈ switchBoxes N v, ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
          ((q.divisors.card : ℝ) ^ j) * boxConvError N r q := hswap
    _ ≤ ∑ _r ∈ switchBoxes N v, (C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_box)) :=
        Finset.sum_le_sum hper_box
    _ = ((switchBoxes N v).card : ℝ) * (C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_box)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_v * (Real.log (N : ℝ)) ^ (15 * (gridB + 1))) *
          (C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_box)) :=
        mul_le_mul_of_nonneg_right hcntN (by positivity)
    _ = (C_v * C_bv) * (N : ℝ) *
          ((Real.log (N : ℝ)) ^ ((15 * (gridB + 1) : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ (-A_box)) := by
        rw [Real.rpow_natCast]; ring
    _ = (C_v * C_bv) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
        rw [← Real.rpow_add hlog_pos]; congr 2; dsimp [A_box]; ring

/-- Weighted Bombieri-Vinogradov sum over all positive-weight switching occupancies and all boxes. -/
theorem switch_box_conv_bv_sum (σ : ℝ) (hσ : σ < 1 / 2) (j : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
        ((q.divisors.card : ℝ) ^ j) * switchBoxErrorSum N q ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  have haux : ∀ l : List (List ℕ), (∀ v ∈ l, v ∈ posSwitchOccs) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
        ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
          ((q.divisors.card : ℝ) ^ j) *
            (l.map (fun v => ChenCore.weightW v * switchBoxError N v q)).sum ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 1))] with N hNe
      have hNeR : Real.exp 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
      have hlog : 0 ≤ Real.log (N : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos 1) hNeR
        rw [Real.log_exp] at h; linarith
      simp only [List.map_nil, List.sum_nil, mul_zero, Finset.sum_const_zero]
      positivity
    | cons v vs ih =>
      have hv := hl v List.mem_cons_self
      have hW := posSwitchOccs_weightW_pos hv
      obtain ⟨C₁, hC₁, hev₁⟩ :=
        switch_box_conv_bv_sum_occ v (posSwitchOccs_mem_allSwitchOccs hv) σ hσ j A hA
      obtain ⟨C₂, hC₂, hev₂⟩ := ih fun u hu => hl u (List.mem_cons_of_mem v hu)
      refine ⟨ChenCore.weightW v * C₁ + C₂, by positivity, ?_⟩
      filter_upwards [hev₁, hev₂] with N h1 h2
      have hsplit :
          ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
            ((q.divisors.card : ℝ) ^ j) *
              ((v :: vs).map (fun u => ChenCore.weightW u * switchBoxError N u q)).sum =
          ChenCore.weightW v *
            (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊, ((q.divisors.card : ℝ) ^ j) * switchBoxError N v q) +
          ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
            ((q.divisors.card : ℝ) ^ j) *
              (vs.map (fun u => ChenCore.weightW u * switchBoxError N u q)).sum := by
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hsplit]
      have hmul : ChenCore.weightW v *
          (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊, ((q.divisors.card : ℝ) ^ j) * switchBoxError N v q) ≤
          ChenCore.weightW v * (C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)) :=
        mul_le_mul_of_nonneg_left h1 hW.le
      have hring : ChenCore.weightW v * (C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)) +
          C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) =
          (ChenCore.weightW v * C₁ + C₂) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by ring
      linarith only [hmul, h2, hring]
  exact haux posSwitchOccs fun _ h => h

end SwitchBoxes
