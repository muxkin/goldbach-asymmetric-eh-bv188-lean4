import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.TwinPrimes.UnconditionalShort

open Finset Filter MeasureTheory
open scoped BigOperators

namespace PrimeBV

/-! ### 1. Basic properties of `li2`, `primeAPError`, and `maxPrimeAPError` -/

lemma li2_eq_integral {x : ℝ} (hx : 2 ≤ x) :
    ChenCore.li2 x = ∫ u in (2 : ℝ)..x, (Real.log u)⁻¹ := by
  unfold ChenCore.li2
  split_ifs with h
  · have hx2 : x = 2 := le_antisymm h hx
    subst hx2
    simp
  · rfl

lemma li2_nonneg (x : ℝ) : 0 ≤ ChenCore.li2 x := by
  unfold ChenCore.li2
  split_ifs with h
  · exact le_rfl
  · push Not at h
    refine intervalIntegral.integral_nonneg h.le fun u hu => ?_
    have hlog : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    exact inv_nonneg.mpr hlog.le

lemma continuousOn_inv_log {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun u : ℝ => (Real.log u)⁻¹) (Set.Icc a b) := by
  intro u hu
  have hu1 : 1 < u := lt_of_lt_of_le ha hu.1
  have hu0 : u ≠ 0 := by linarith
  have hlog : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
  exact ((Real.continuousAt_log hu0).inv₀ hlog).continuousWithinAt

lemma li2_le_div_log_two {x : ℝ} (hx : 0 ≤ x) :
    ChenCore.li2 x ≤ x / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold ChenCore.li2
  split_ifs with h
  · positivity
  · push Not at h
    have hi1 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 x :=
      (continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc h.le
    have hi2 : IntervalIntegrable (fun _ : ℝ => (Real.log 2)⁻¹) volume 2 x :=
      intervalIntegrable_const
    have hle : ∫ u in (2 : ℝ)..x, (Real.log u)⁻¹ ≤ ∫ _u in (2 : ℝ)..x, (Real.log 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on h.le hi1 hi2 fun u hu => ?_
      have hlog_ge : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu.1
      exact inv_anti₀ hlog2 hlog_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hsub : (x - 2) * (Real.log 2)⁻¹ ≤ x / Real.log 2 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hlog2.le)
    exact hle.trans hsub

lemma primeAPCount_nat_le (N : ℕ) (q c : ℕ) :
    ((Finset.Icc 1 N).filter (fun p => p.Prime ∧ Nat.mod p q = c)).card ≤ N / q + 1 := by
  let S := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ Nat.mod p q = c)
  have hcard : S.card ≤ (Finset.range (N / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p => p / q)
    · intro p hp
      have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hpN))
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.2
      have h2 := (Finset.mem_filter.mp hp₂).2.2
      change p₁ / q = p₂ / q at heq
      calc p₁ = Nat.mod p₁ q + q * (p₁ / q) := (Nat.mod_add_div p₁ q).symm
        _ = Nat.mod p₂ q + q * (p₂ / q) := by rw [h1, h2, heq]
        _ = p₂ := Nat.mod_add_div p₂ q
  simpa [S] using hcard

lemma primeAPCount_le_div_add_one {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    (ChenCore.primeAPCount x q c : ℝ) ≤ x / (q : ℝ) + 1 := by
  unfold ChenCore.primeAPCount
  have hnat : (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ Nat.mod p q = c)).card : ℝ) ≤
      ((⌊x⌋₊ / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast primeAPCount_nat_le ⌊x⌋₊ q c
  have hdiv : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hfl : (⌊x⌋₊ : ℝ) / (q : ℝ) ≤ x / (q : ℝ) :=
    div_le_div_of_nonneg_right (Nat.floor_le hx) (by positivity)
  linarith

lemma primeAPCount_le_floor (x : ℝ) (q c : ℕ) :
    ChenCore.primeAPCount x q c ≤ ⌊x⌋₊ := by
  unfold ChenCore.primeAPCount
  calc ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ Nat.mod p q = c)).card
      ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_filter_le _ _
    _ = ⌊x⌋₊ := by simp

lemma primeAPError_le_trivial {X x : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) (q : ℕ) :
    ChenCore.primeAPError x q ≤ (⌊X⌋₊ : ℝ) + X / Real.log 2 := by
  have hX0 : 0 ≤ X := hx0.trans hxX
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold ChenCore.primeAPError
  split_ifs with hq
  · positivity
  · apply Finset.sup'_le
    intro c _
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
    have htot1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hcnt : (ChenCore.primeAPCount x q c : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
      exact_mod_cast (primeAPCount_le_floor x q c).trans (Nat.floor_mono hxX)
    have hli : ChenCore.li2 x / (q.totient : ℝ) ≤ X / Real.log 2 := by
      calc ChenCore.li2 x / (q.totient : ℝ)
          ≤ ChenCore.li2 x / 1 := div_le_div_of_nonneg_left (li2_nonneg x) zero_lt_one htot1
        _ = ChenCore.li2 x := div_one _
        _ ≤ x / Real.log 2 := li2_le_div_log_two hx0
        _ ≤ X / Real.log 2 := div_le_div_of_nonneg_right hxX hlog2.le
    have hcnt_nn : (0 : ℝ) ≤ (ChenCore.primeAPCount x q c : ℝ) := by positivity
    have hli_nn : 0 ≤ ChenCore.li2 x / (q.totient : ℝ) :=
      div_nonneg (li2_nonneg x) (by positivity)
    rw [abs_le]
    constructor <;> linarith

lemma bddAbove_primeAPError_image (X : ℝ) (q : ℕ) :
    BddAbove (Set.image (fun x => ChenCore.primeAPError x q) (Set.Icc 0 X)) := by
  refine ⟨(⌊X⌋₊ : ℝ) + max X 0 / Real.log 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hX : 0 ≤ X := hx.1.trans hx.2
  have h := primeAPError_le_trivial hx.1 hx.2 q
  rwa [max_eq_left hX]

lemma maxPrimeAPError_nonneg (X : ℝ) (q : ℕ) :
    0 ≤ ChenCore.maxPrimeAPError X q := by
  unfold ChenCore.maxPrimeAPError
  by_cases hX : 0 ≤ X
  · have hmem : ChenCore.primeAPError 0 q ∈
        Set.image (fun x => ChenCore.primeAPError x q) (Set.Icc 0 X) :=
      ⟨0, ⟨le_rfl, hX⟩, rfl⟩
    exact (ChenCore.primeAPError_nonneg 0 q).trans (le_csSup (bddAbove_primeAPError_image X q) hmem)
  · push Not at hX
    have hempty : Set.Icc (0 : ℝ) X = ∅ := Set.Icc_eq_empty_of_lt hX
    rw [hempty, Set.image_empty, Real.sSup_empty]

lemma primeAPError_le_maxPrimeAPError {X x : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) (q : ℕ) :
    ChenCore.primeAPError x q ≤ ChenCore.maxPrimeAPError X q := by
  unfold ChenCore.maxPrimeAPError
  exact le_csSup (bddAbove_primeAPError_image X q) ⟨x, ⟨hx0, hxX⟩, rfl⟩

lemma abs_primeAPCount_sub_li2_le_primeAPError (x : ℝ) {q c : ℕ}
    (hc : c < q) (hcop : Nat.Coprime c q) :
    |(ChenCore.primeAPCount x q c : ℝ) - ChenCore.li2 x / (q.totient : ℝ)| ≤
      ChenCore.primeAPError x q := by
  have hq : q ≠ 0 := by omega
  unfold ChenCore.primeAPError
  rw [dite_eq_right hq]
  exact Finset.le_sup'
    (f := fun a => |(ChenCore.primeAPCount x q a : ℝ) - ChenCore.li2 x / (q.totient : ℝ)|)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcop⟩)

lemma abs_primeAPCount_sub_li2_le_max {X x : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X)
    {q c : ℕ} (hc : c < q) (hcop : Nat.Coprime c q) :
    |(ChenCore.primeAPCount x q c : ℝ) - ChenCore.li2 x / (q.totient : ℝ)| ≤
      ChenCore.maxPrimeAPError X q :=
  (abs_primeAPCount_sub_li2_le_primeAPError x hc hcop).trans
    (primeAPError_le_maxPrimeAPError hx0 hxX q)

lemma maxPrimeAPError_le_pointwise {X : ℝ} (hX : 2 ≤ X) {q : ℕ} (hq1 : 1 ≤ q)
    (hqX : (q : ℝ) ≤ X) :
    ChenCore.maxPrimeAPError X q ≤ 6 * X * (1 + Real.log X) / (q : ℝ) := by
  have hX0 : 0 ≤ X := by linarith
  have hne : (Set.image (fun x => ChenCore.primeAPError x q) (Set.Icc 0 X)).Nonempty :=
    ⟨ChenCore.primeAPError 0 q, 0, ⟨le_rfl, hX0⟩, rfl⟩
  unfold ChenCore.maxPrimeAPError
  refine csSup_le hne ?_
  rintro _ ⟨x, ⟨hx0, hxX⟩, rfl⟩
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlog_q_le : Real.log (q : ℝ) ≤ Real.log X := Real.log_le_log hq_pos hqX
  have htot := ExceptionalModuli.div_totient_le_two_mul_one_add_log q hq1
  have hinv_tot : (1 : ℝ) / (q.totient : ℝ) ≤ 2 * (1 + Real.log X) / (q : ℝ) := by
    have hqtot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have h1 : (q : ℝ) / (q.totient : ℝ) ≤ 2 * (1 + Real.log X) := by linarith
    have h2 : (1 : ℝ) / (q.totient : ℝ) = ((q : ℝ) / (q.totient : ℝ)) / (q : ℝ) := by
      field_simp
    rw [h2]
    exact div_le_div_of_nonneg_right h1 hq_pos.le
  dsimp only
  unfold ChenCore.primeAPError
  rw [dite_eq_right hq0]
  apply Finset.sup'_le
  intro c _
  have hcnt : (ChenCore.primeAPCount x q c : ℝ) ≤ 2 * X / (q : ℝ) := by
    have h1 := primeAPCount_le_div_add_one hx0 hq1 c
    have h2 : x / (q : ℝ) ≤ X / (q : ℝ) := div_le_div_of_nonneg_right hxX hq_pos.le
    have h3 : (1 : ℝ) ≤ X / (q : ℝ) := (one_le_div hq_pos).mpr hqX
    have h4 : X / (q : ℝ) + X / (q : ℝ) = 2 * X / (q : ℝ) := by ring
    linarith
  have hcnt2 : (ChenCore.primeAPCount x q c : ℝ) ≤ 2 * X * (1 + Real.log X) / (q : ℝ) := by
    have h1 : 2 * X / (q : ℝ) ≤ 2 * X * (1 + Real.log X) / (q : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hq_pos.le
      nlinarith
    exact hcnt.trans h1
  have hli : ChenCore.li2 x / (q.totient : ℝ) ≤ 4 * X * (1 + Real.log X) / (q : ℝ) := by
    have hli1 : ChenCore.li2 x ≤ X / Real.log 2 :=
      (li2_le_div_log_two hx0).trans (div_le_div_of_nonneg_right hxX hlog2_pos.le)
    have hli2 : X / Real.log 2 ≤ 2 * X := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    have hli3 : ChenCore.li2 x ≤ 2 * X := hli1.trans hli2
    calc ChenCore.li2 x / (q.totient : ℝ)
        = ChenCore.li2 x * (1 / (q.totient : ℝ)) := by ring
      _ ≤ (2 * X) * (2 * (1 + Real.log X) / (q : ℝ)) :=
          mul_le_mul hli3 hinv_tot (by positivity) (by linarith)
      _ = 4 * X * (1 + Real.log X) / (q : ℝ) := by ring
  have hcnt_nn : (0 : ℝ) ≤ (ChenCore.primeAPCount x q c : ℝ) := by positivity
  have hli_nn : 0 ≤ ChenCore.li2 x / (q.totient : ℝ) :=
    div_nonneg (li2_nonneg x) (by positivity)
  have hcomb : 2 * X * (1 + Real.log X) / (q : ℝ) + 4 * X * (1 + Real.log X) / (q : ℝ) =
      6 * X * (1 + Real.log X) / (q : ℝ) := by ring
  rw [abs_le]
  constructor <;> linarith

/-! ### 2. Maximal-endpoint von Mangoldt BV via uniform grid -/

private noncomputable def psiAP (x : ℝ) (q c : ℕ) : ℝ :=
  OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c

private lemma psiAP_mono {x y : ℝ} (hxy : x ≤ y) (q c : ℕ) :
    psiAP x q c ≤ psiAP y q c := by
  unfold psiAP OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  exact Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))

private lemma abs_psiAP_sub_le_endpointError (x : ℝ) {q c : ℕ}
    (hc : c < q) (hcop : Nat.Coprime c q) :
    |psiAP x q c - x / (q.totient : ℝ)| ≤ (OAI.LargePrimeGaps.endpointError x q : ℝ) := by
  have h := Finset.le_sup
    (f := fun a => if Nat.Coprime a q then
      NNReal.mk (|OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q a -
        x / (q.totient : ℝ)|) (abs_nonneg _) else 0)
    (Finset.mem_range.mpr hc)
  have hr := NNReal.coe_le_coe.mpr h
  simpa only [ite_eq_left hcop, NNReal.coe_mk, OAI.LargePrimeGaps.endpointError, psiAP] using hr

private lemma endpointError_zero (q : ℕ) :
    (OAI.LargePrimeGaps.endpointError 0 q : ℝ) = 0 := by
  have hnn : OAI.LargePrimeGaps.endpointError 0 q = 0 := by
    apply le_antisymm _ bot_le
    unfold OAI.LargePrimeGaps.endpointError
    apply Finset.sup_le
    intro c _
    split_ifs
    · apply NNReal.coe_le_coe.mp
      simp [OAI.LargePrimeGaps.residuePrefix, OAI.LargePrimeGaps.residueSlice]
    · exact le_rfl
  exact_mod_cast hnn

private noncomputable def gridPsiBound (X : ℝ) (K q : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 K, (OAI.LargePrimeGaps.endpointError ((j : ℝ) * X / (K : ℝ)) q : ℝ)) +
    X / ((K : ℝ) * (q.totient : ℝ))

private lemma gridPsiBound_nonneg {X : ℝ} (hX : 0 ≤ X) (K q : ℕ) :
    0 ≤ gridPsiBound X K q := by
  unfold gridPsiBound
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ => (OAI.LargePrimeGaps.endpointError _ q).coe_nonneg)
    (by positivity)

private lemma endpointError_le_gridPsiBound {X : ℝ} (hX : 0 < X) {K : ℕ} (hK : 1 ≤ K)
    {x : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) {q : ℕ} (hq : 1 ≤ q) :
    (OAI.LargePrimeGaps.endpointError x q : ℝ) ≤ gridPsiBound X K q := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have htotpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hi_ex : ∃ i < K, (i : ℝ) * X / (K : ℝ) ≤ x ∧ x ≤ ((i + 1 : ℕ) : ℝ) * X / (K : ℝ) := by
    by_cases hxeq : x = X
    · refine ⟨K - 1, by omega, ?_, ?_⟩
      · rw [hxeq]
        have hle : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
        calc ((K - 1 : ℕ) : ℝ) * X / (K : ℝ)
            ≤ (K : ℝ) * X / (K : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hX.le) hKpos.le
          _ = X := mul_div_cancel_left₀ X hKpos.ne'
      · rw [hxeq]
        have hadd : ((K - 1 + 1 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel hK
        rw [hadd, mul_div_cancel_left₀ X hKpos.ne']
    · have hxlt : x < X := lt_of_le_of_ne hxX hxeq
      let i := ⌊x * (K : ℝ) / X⌋₊
      have hlt : x * (K : ℝ) / X < (K : ℝ) := by
        rw [div_lt_iff₀ hX]
        nlinarith
      have hi_lt : i < K := (Nat.floor_lt (by positivity)).mpr hlt
      refine ⟨i, hi_lt, ?_, ?_⟩
      · have h1 : (i : ℝ) ≤ x * (K : ℝ) / X := Nat.floor_le (by positivity)
        rw [div_le_iff₀ hKpos]
        have h2 := (le_div_iff₀ hX).mp h1
        linarith
      · have h1 : x * (K : ℝ) / X < (i : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [le_div_iff₀ hKpos]
        have h2 := (div_lt_iff₀ hX).mp h1
        push_cast
        linarith
  rcases hi_ex with ⟨i, hiK, hLx, hxR⟩
  let xL : ℝ := (i : ℝ) * X / (K : ℝ)
  let xR : ℝ := ((i + 1 : ℕ) : ℝ) * X / (K : ℝ)
  have hdiff : xR - xL = X / (K : ℝ) := by
    dsimp [xL, xR]
    push_cast
    ring
  have hpair : (OAI.LargePrimeGaps.endpointError xL q : ℝ) +
      (OAI.LargePrimeGaps.endpointError xR q : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 K, (OAI.LargePrimeGaps.endpointError ((j : ℝ) * X / (K : ℝ)) q : ℝ) := by
    by_cases hi0 : i = 0
    · subst hi0
      have hxL0 : xL = 0 := by simp [xL]
      rw [hxL0, endpointError_zero, zero_add]
      have hmem : (1 : ℕ) ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
      have h1 := Finset.single_le_sum (s := Finset.Icc 1 K)
        (f := fun (j : ℕ) => (OAI.LargePrimeGaps.endpointError ((j : ℝ) * X / (K : ℝ)) q : ℝ))
        (fun j _ => (OAI.LargePrimeGaps.endpointError ((j : ℝ) * X / (K : ℝ)) q).coe_nonneg) hmem
      simpa [xR] using h1
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hsub : ({i, i + 1} : Finset ℕ) ⊆ Finset.Icc 1 K := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_Icc.mpr ⟨hi1, hiK.le⟩
        · have hj2 : j = i + 1 := Finset.mem_singleton.mp hj'
          subst hj2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hne : i ∉ ({i + 1} : Finset ℕ) := by simp
      calc (OAI.LargePrimeGaps.endpointError xL q : ℝ) +
            (OAI.LargePrimeGaps.endpointError xR q : ℝ)
          = ∑ j ∈ ({i, i + 1} : Finset ℕ),
              (OAI.LargePrimeGaps.endpointError ((j : ℝ) * X / (K : ℝ)) q : ℝ) := by
            rw [Finset.sum_insert hne, Finset.sum_singleton]
        _ ≤ ∑ j ∈ Finset.Icc 1 K,
              (OAI.LargePrimeGaps.endpointError ((j : ℝ) * X / (K : ℝ)) q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun j _ _ => (OAI.LargePrimeGaps.endpointError _ q).coe_nonneg)
  change (OAI.LargePrimeGaps.endpointError x q : ℝ) ≤
    (⟨gridPsiBound X K q, gridPsiBound_nonneg hX.le K q⟩ : NNReal)
  apply NNReal.coe_le_coe.mpr
  unfold OAI.LargePrimeGaps.endpointError
  apply Finset.sup_le
  intro c hc
  split_ifs with hcop
  · apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_mk]
    have hEL := abs_psiAP_sub_le_endpointError xL (Finset.mem_range.mp hc) hcop
    have hER := abs_psiAP_sub_le_endpointError xR (Finset.mem_range.mp hc) hcop
    have hmonoL : psiAP xL q c ≤ psiAP x q c := psiAP_mono hLx q c
    have hmonoR : psiAP x q c ≤ psiAP xR q c := psiAP_mono hxR q c
    have hdivL : xL / (q.totient : ℝ) ≤ x / (q.totient : ℝ) :=
      div_le_div_of_nonneg_right hLx htotpos.le
    have hdivR : x / (q.totient : ℝ) ≤ xR / (q.totient : ℝ) :=
      div_le_div_of_nonneg_right hxR htotpos.le
    have hdiff_div : xR / (q.totient : ℝ) - xL / (q.totient : ℝ) =
        X / ((K : ℝ) * (q.totient : ℝ)) := by
      rw [← sub_div, hdiff, div_div]
    have hEL_nn : 0 ≤ (OAI.LargePrimeGaps.endpointError xL q : ℝ) :=
      (OAI.LargePrimeGaps.endpointError xL q).coe_nonneg
    have hER_nn : 0 ≤ (OAI.LargePrimeGaps.endpointError xR q : ℝ) :=
      (OAI.LargePrimeGaps.endpointError xR q).coe_nonneg
    rw [abs_le] at hEL hER ⊢
    change -(gridPsiBound X K q) ≤ psiAP x q c - x / (q.totient : ℝ) ∧
      psiAP x q c - x / (q.totient : ℝ) ≤ gridPsiBound X K q
    unfold gridPsiBound
    constructor <;> linarith
  · exact bot_le

private lemma grid_psi_bv {σ A : ℝ} (hσ0 : 0 < σ) (hσ : σ < 1 / 2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      ∃ K : ℕ, 1 ≤ K ∧
        (∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, gridPsiBound X K q) ≤ C * X * (Real.log X) ^ (-A) := by
  let σ' : ℝ := (σ + 1 / 2) / 2
  have hσ_lt : σ < σ' := by dsimp [σ']; linarith
  have hσ'_lt : σ' < 1 / 2 := by dsimp [σ']; linarith
  have hσ'_pos : 0 < σ' := by dsimp [σ']; linarith
  let B : ℝ := A + 2
  have hB : 0 < B := by dsimp [B]; linarith
  let A' : ℝ := A + B + 1
  have hA' : 0 < A' := by dsimp [A', B]; linarith
  obtain ⟨M, hM, hBV⟩ := OAI.LargePrimeGaps.roughFifthBVSubHalf σ' A' hσ'_lt hA'
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hBV
  let C : ℝ := M * (2 : ℝ) ^ (A' + 1) + 2 * Real.exp 1
  refine ⟨C, by positivity, ?_⟩
  have hdiff_pos : 0 < σ' - σ := sub_pos.mpr hσ_lt
  have hlog1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow B (by norm_num : (0 : ℝ) < 1 / 4)
  have hlog2 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (B * σ') (by linarith : 0 < (σ' - σ) / 2)
  have hpow_big : ∀ᶠ X : ℝ in Filter.atTop, max (2 * max x₀ 2) (2 ^ (2 / (σ' - σ))) ≤ X ^ (1 / 2 : ℝ) := by
    have ht : Filter.Tendsto (fun X : ℝ => X ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    exact ht.eventually_ge_atTop _
  have hpow_σ' : ∀ᶠ X : ℝ in Filter.atTop, (2 : ℝ) ^ σ' ≤ X ^ ((σ' - σ) / 2) := by
    have ht : Filter.Tendsto (fun X : ℝ => X ^ ((σ' - σ) / 2)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by linarith)
    exact ht.eventually_ge_atTop _
  have hpow_14 : ∀ᶠ X : ℝ in Filter.atTop, (2 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    have ht : Filter.Tendsto (fun X : ℝ => X ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    exact ht.eventually_ge_atTop _
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 2), hlog1, hlog2, hpow_big, hpow_σ', hpow_14]
    with X hXe hL1 hL2 hbig h2s h214
  have hX1 : 1 < X := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (2 : ℝ)]) hXe
  have hXpos : 0 < X := by linarith
  have hlogX_ge : 2 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 2) hXe
    rwa [Real.log_exp] at h
  have hlogX_pos : 0 < Real.log X := by linarith
  let K : ℕ := ⌈(Real.log X) ^ B⌉₊
  have hKB_ge : (Real.log X) ^ B ≤ (K : ℝ) := Nat.le_ceil _
  have hKB_ge1 : (1 : ℝ) ≤ (Real.log X) ^ B := Real.one_le_rpow (by linarith) hB.le
  have hK1 : 1 ≤ K := by exact_mod_cast (hKB_ge1.trans hKB_ge)
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_le : (K : ℝ) ≤ 2 * (Real.log X) ^ B := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log X) ^ B)
    change (K : ℝ) < (Real.log X) ^ B + 1 at hlt
    linarith
  have hK_le_sqrt : (K : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
    calc (K : ℝ) ≤ 2 * (Real.log X) ^ B := hK_le
      _ ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) :=
          mul_le_mul h214 hL1 (by positivity) (by positivity)
      _ = X ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hXpos]
          norm_num
  have hXK_ge_sqrt : X ^ (1 / 2 : ℝ) ≤ X / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    calc X ^ (1 / 2 : ℝ) * (K : ℝ)
        ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hK_le_sqrt (by positivity)
      _ = X := by
          rw [← Real.rpow_add hXpos]
          norm_num
  have hKσ'_le : (K : ℝ) ^ σ' ≤ X ^ (σ' - σ) := by
    calc (K : ℝ) ^ σ'
        ≤ (2 * (Real.log X) ^ B) ^ σ' := Real.rpow_le_rpow hKpos.le hK_le hσ'_pos.le
      _ = (2 : ℝ) ^ σ' * ((Real.log X) ^ B) ^ σ' :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ σ' * (Real.log X) ^ (B * σ') := by
          rw [← Real.rpow_mul hlogX_pos.le]
      _ ≤ X ^ ((σ' - σ) / 2) * X ^ ((σ' - σ) / 2) :=
          mul_le_mul h2s hL2 (by positivity) (by positivity)
      _ = X ^ (σ' - σ) := by
          rw [← Real.rpow_add hXpos]
          congr 1; ring
  have hXσ_le_XKσ' : X ^ σ ≤ (X / (K : ℝ)) ^ σ' := by
    rw [Real.div_rpow hXpos.le hKpos.le, le_div_iff₀ (Real.rpow_pos_of_pos hKpos σ')]
    calc X ^ σ * (K : ℝ) ^ σ'
        ≤ X ^ σ * X ^ (σ' - σ) := mul_le_mul_of_nonneg_left hKσ'_le (by positivity)
      _ = X ^ σ' := by
          rw [← Real.rpow_add hXpos]
          congr 1; ring
  refine ⟨K, hK1, ?_⟩
  unfold gridPsiBound
  rw [Finset.sum_add_distrib]
  have hpart1 :
      (∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊,
        ∑ j ∈ Finset.Icc 1 K, (OAI.LargePrimeGaps.endpointError ((j : ℝ) * X / (K : ℝ)) q : ℝ)) ≤
      M * (2 : ℝ) ^ (A' + 1) * X * (Real.log X) ^ (-A) := by
    rw [Finset.sum_comm]
    have hj_bound : ∀ j ∈ Finset.Icc 1 K,
        (∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊,
          (OAI.LargePrimeGaps.endpointError ((j : ℝ) * X / (K : ℝ)) q : ℝ)) ≤
        M * (2 : ℝ) ^ A' * X * (Real.log X) ^ (-A') := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      let xj : ℝ := (j : ℝ) * X / (K : ℝ)
      have hxj_ge : X / (K : ℝ) ≤ xj := by
        dsimp [xj]
        exact div_le_div_of_nonneg_right (by nlinarith) hKpos.le
      have hxj_ge_sqrt : X ^ (1 / 2 : ℝ) ≤ xj := hXK_ge_sqrt.trans hxj_ge
      have hxj_ge_x0 : x₀ ≤ xj := by
        have h1 : x₀ ≤ 2 * max x₀ 2 := by
          have : x₀ ≤ max x₀ 2 := le_max_left x₀ 2
          have : (2 : ℝ) ≤ max x₀ 2 := le_max_right x₀ 2
          linarith
        exact h1.trans ((le_max_left _ _).trans (hbig.trans hxj_ge_sqrt))
      have hxj_le : xj ≤ X := by
        dsimp [xj]
        rw [div_le_iff₀ hKpos, mul_comm X]
        exact mul_le_mul_of_nonneg_right hjK hXpos.le
      have hXσ_le_xj : X ^ σ ≤ xj ^ σ' :=
        hXσ_le_XKσ'.trans (Real.rpow_le_rpow (by positivity) hxj_ge hσ'_pos.le)
      have hlog_xj : (1 / 2 : ℝ) * Real.log X ≤ Real.log xj := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hXpos (1 / 2 : ℝ)) hxj_ge_sqrt
        rwa [Real.log_rpow hXpos] at h1
      have hlog_xj_pos : 0 < Real.log xj := by linarith
      have hrpow_log : (Real.log xj) ^ (-A') ≤ (2 : ℝ) ^ A' * (Real.log X) ^ (-A') := by
        rw [Real.rpow_neg hlog_xj_pos.le, Real.rpow_neg hlogX_pos.le]
        have h1 : (Real.log X / 2) ^ A' ≤ (Real.log xj) ^ A' :=
          Real.rpow_le_rpow (by positivity) (by linarith) hA'.le
        rw [Real.div_rpow hlogX_pos.le (by norm_num)] at h1
        have h2 := inv_anti₀ (by positivity : 0 < (Real.log X) ^ A' / (2 : ℝ) ^ A') h1
        rw [inv_div, div_eq_mul_inv] at h2
        exact h2
      have hsub : Finset.Icc 1 ⌊X ^ σ⌋₊ ⊆ Finset.Icc 1 ⌊xj ^ σ'⌋₊ :=
        Finset.Icc_subset_Icc_right (Nat.floor_mono hXσ_le_xj)
      calc ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, (OAI.LargePrimeGaps.endpointError xj q : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 ⌊xj ^ σ'⌋₊, (OAI.LargePrimeGaps.endpointError xj q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun q _ _ => (OAI.LargePrimeGaps.endpointError xj q).coe_nonneg)
        _ ≤ M * xj * (Real.log xj) ^ (-A') := hx₀ xj hxj_ge_x0
        _ ≤ M * X * ((2 : ℝ) ^ A' * (Real.log X) ^ (-A')) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hxj_le hM.le) hrpow_log (by positivity) (by positivity)
        _ = M * (2 : ℝ) ^ A' * X * (Real.log X) ^ (-A') := by ring
    calc ∑ j ∈ Finset.Icc 1 K, ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊,
            (OAI.LargePrimeGaps.endpointError ((j : ℝ) * X / (K : ℝ)) q : ℝ)
        ≤ ∑ _j ∈ Finset.Icc 1 K, (M * (2 : ℝ) ^ A' * X * (Real.log X) ^ (-A')) :=
          Finset.sum_le_sum hj_bound
      _ = (K : ℝ) * (M * (2 : ℝ) ^ A' * X * (Real.log X) ^ (-A')) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Real.log X) ^ B) * (M * (2 : ℝ) ^ A' * X * (Real.log X) ^ (-A')) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = M * ((2 : ℝ) * (2 : ℝ) ^ A') * X * ((Real.log X) ^ B * (Real.log X) ^ (-A')) := by ring
      _ = M * (2 : ℝ) ^ (A' + 1) * X * (Real.log X) ^ (-(A + 1)) := by
          rw [← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (1 : ℝ) + A' ≠ 0),
            ← Real.rpow_add hlogX_pos]
          congr 2
          · ring
          · dsimp [A']; ring
      _ ≤ M * (2 : ℝ) ^ (A' + 1) * X * (Real.log X) ^ (-A) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpart2 :
      (∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, X / ((K : ℝ) * (q.totient : ℝ))) ≤
      2 * Real.exp 1 * X * (Real.log X) ^ (-A) := by
    have hrew : (∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, X / ((K : ℝ) * (q.totient : ℝ))) =
        (X / (K : ℝ)) * ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, (1 : ℝ) / (q.totient : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hrew]
    have hQ1 : 1 ≤ ⌊X ^ σ⌋₊ := by
      have h1 : (1 : ℝ) ≤ X ^ σ := Real.one_le_rpow hX1.le hσ0.le
      exact Nat.le_floor (by simpa using h1)
    have htot_sum : ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, (1 : ℝ) / (q.totient : ℝ) ≤
        2 * Real.exp 1 * Real.log X := by
      have h1 := ExceptionalModuli.sum_inv_totient_le ⌊X ^ σ⌋₊ hQ1
      have hQle : (⌊X ^ σ⌋₊ : ℝ) ≤ X :=
        (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hX1.le (by linarith))
      have hlog_le : Real.log (⌊X ^ σ⌋₊ : ℝ) ≤ Real.log X :=
        Real.log_le_log (by exact_mod_cast hQ1) hQle
      calc ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, (1 : ℝ) / (q.totient : ℝ)
          ≤ Real.exp 1 * (1 + Real.log (⌊X ^ σ⌋₊ : ℝ)) := h1
        _ ≤ Real.exp 1 * (2 * Real.log X) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
            linarith
        _ = 2 * Real.exp 1 * Real.log X := by ring
    have hXK_le : X / (K : ℝ) ≤ X * (Real.log X) ^ (-B) := by
      rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hXpos.le (Real.rpow_pos_of_pos hlogX_pos B) hKB_ge
    calc (X / (K : ℝ)) * ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, (1 : ℝ) / (q.totient : ℝ)
        ≤ (X * (Real.log X) ^ (-B)) * (2 * Real.exp 1 * Real.log X) :=
          mul_le_mul hXK_le htot_sum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 2 * Real.exp 1 * X * ((Real.log X) ^ (-B) * (Real.log X) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 2 * Real.exp 1 * X * (Real.log X) ^ (-(A + 1)) := by
          rw [← Real.rpow_add hlogX_pos]
          congr 2; dsimp [B]; ring
      _ ≤ 2 * Real.exp 1 * X * (Real.log X) ^ (-A) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc (∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊,
          ∑ j ∈ Finset.Icc 1 K, (OAI.LargePrimeGaps.endpointError ((j : ℝ) * X / (K : ℝ)) q : ℝ)) +
        ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, X / ((K : ℝ) * (q.totient : ℝ))
      ≤ M * (2 : ℝ) ^ (A' + 1) * X * (Real.log X) ^ (-A) +
        2 * Real.exp 1 * X * (Real.log X) ^ (-A) := (add_le_add hpart1 hpart2)
    _ = C * X * (Real.log X) ^ (-A) := by dsimp [C]; ring

/-! ### 3. Prime-power removal and Abel summation to `E_π` -/

private noncomputable def thetaAP (x : ℝ) (q c : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ Nat.mod p q = c), Real.log (p : ℝ)

private lemma vonMangoldt_nonprime_sum_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / Real.log 2 := by
  classical
  let S := (Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hEq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime <;> by_cases hv : ArithmeticFunction.vonMangoldt n = 0 <;> simp [hp, hv]
  rw [hEq]
  let P := (Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 1 (Nat.log 2 N))
  have hsub : S ⊆ P.image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hnI, hnp, hnv⟩ := Finset.mem_filter.mp hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp hnI).2
    obtain ⟨p, k, hp, hkpos, hpkn⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
    have hpP : p.Prime := Nat.prime_iff.mpr hp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hpkn
      exact hnp (hpkn ▸ hpP)
    have hp_sq : p * p ≤ N := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hpP.pos hk2
        _ = n := hpkn
        _ ≤ N := hnN
    have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq
    have hk_le : k ≤ Nat.log 2 N := by
      refine Nat.le_log_of_pow_le (by decide : 1 < 2) ?_
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hpP.two_le k
        _ = n := hpkn
        _ ≤ N := hnN
    refine Finset.mem_image.mpr ⟨(p, k), ?_, hpkn⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, hp_le⟩, Finset.mem_Icc.mpr ⟨by omega, hk_le⟩⟩
  have hcard : S.card ≤ Nat.sqrt N * Nat.log 2 N := by
    calc S.card ≤ (P.image (fun pk => pk.1 ^ pk.2)).card := Finset.card_le_card hsub
      _ ≤ P.card := Finset.card_image_le
      _ = Nat.sqrt N * Nat.log 2 N := by simp [P]
  have hsum_le : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ (S.card : ℝ) * Real.log (N : ℝ) := by
    calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
        ≤ ∑ _n ∈ S, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hnI.1) (by exact_mod_cast hnI.2))
      _ = (S.card : ℝ) * Real.log (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsqrt : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact_mod_cast Nat.sqrt_le N
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hnatlog : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 N)) hpow
    rwa [Real.log_pow] at hl
  have hcardR : (S.card : ℝ) ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2) := by
    calc (S.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard
      _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2) :=
          mul_le_mul hsqrt hnatlog (by positivity) (Real.sqrt_nonneg _)
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      ≤ (S.card : ℝ) * Real.log (N : ℝ) := hsum_le
    _ ≤ (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2)) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hcardR hlogN_nn
    _ = Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / Real.log 2 := by ring

private lemma abs_psiAP_sub_thetaAP_le {X x : ℝ} (hX : 2 ≤ X) (hx0 : 0 ≤ x) (hxX : x ≤ X)
    (q c : ℕ) :
    |psiAP x q c - thetaAP x q c| ≤ Real.sqrt X * (Real.log X) ^ 2 / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hIoc_eq : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have htheta_eq : thetaAP x q c =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = c ∧ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    unfold thetaAP
    refine Finset.sum_congr ?_ fun n hn => ?_
    · ext n; simp only [Finset.mem_filter]; tauto
    · have hp := (Finset.mem_filter.mp hn).2.2
      exact (ArithmeticFunction.vonMangoldt_apply_prime hp).symm
  have hpsi_eq : psiAP x q c =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = c),
        ArithmeticFunction.vonMangoldt n := by
    unfold psiAP OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
    rw [hIoc_eq]
    rfl
  have hsub_eq : psiAP x q c - thetaAP x q c =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = c ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    rw [hpsi_eq, htheta_eq]
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = c))
      Nat.Prime ArithmeticFunction.vonMangoldt).symm
    have h1 : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = c)).filter Nat.Prime =
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = c ∧ n.Prime) := by
      ext n; simp only [Finset.mem_filter]; tauto
    have h2 : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = c)).filter (fun n => ¬ n.Prime) =
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = c ∧ ¬ n.Prime) := by
      ext n; simp only [Finset.mem_filter]; tauto
    rw [h1, h2] at hsplit
    linarith
  rw [hsub_eq]
  have hnn : 0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = c ∧ ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_of_nonneg hnn]
  by_cases hfl : 2 ≤ ⌊x⌋₊
  · have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = c ∧ ¬ n.Prime) ⊆
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, _, hnp⟩
      exact Finset.mem_filter.mpr ⟨hI, hnp⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => ArithmeticFunction.vonMangoldt n)
      hsub (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have h2 := vonMangoldt_nonprime_sum_le ⌊x⌋₊ hfl
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ X := (Nat.floor_le hx0).trans hxX
    have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
    have h3 : Real.sqrt (⌊x⌋₊ : ℝ) * (Real.log (⌊x⌋₊ : ℝ)) ^ 2 / Real.log 2 ≤
        Real.sqrt X * (Real.log X) ^ 2 / Real.log 2 := by
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      refine mul_le_mul (Real.sqrt_le_sqrt hfl_le) ?_ (sq_nonneg _) (Real.sqrt_nonneg X)
      have hl : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log X := Real.log_le_log hfl_pos hfl_le
      have hl0 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ⌊x⌋₊))
      nlinarith
    exact (h1.trans h2).trans h3
  · have hzero : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.mod n q = c ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hn1 : n = 1 := by omega
      subst hn1
      simp
    rw [hzero]
    positivity

private lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * (Real.log t) ^ 2)⁻¹) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h := ((Real.hasDerivAt_log ht0).inv hlog).neg
  refine h.congr_deriv ?_
  field_simp

private lemma continuousOn_inv_mul_log_sq {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun u : ℝ => (u * (Real.log u) ^ 2)⁻¹) (Set.Icc a b) := by
  intro u hu
  have hu1 : 1 < u := lt_of_lt_of_le ha hu.1
  have hu0 : u ≠ 0 := by linarith
  have hlog : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
  have hden : u * (Real.log u) ^ 2 ≠ 0 := mul_ne_zero hu0 (pow_ne_zero 2 hlog)
  exact ((continuousAt_id.mul ((Real.continuousAt_log hu0).pow 2)).inv₀ hden).continuousWithinAt

private lemma integral_inv_mul_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, (t * (Real.log t) ^ 2)⁻¹ = (Real.log a)⁻¹ - (Real.log b)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_neg_inv_log (lt_of_lt_of_le ha ht.1)
  have hint : IntervalIntegrable (fun u : ℝ => (u * (Real.log u) ^ 2)⁻¹) volume a b :=
    (continuousOn_inv_mul_log_sq ha).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (t : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) t volume) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) t volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = (fun x => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (t : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) t volume) :
    (∫ x in t, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in t, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = (fun x => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_aux s f t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma abel_sum_log_inv (a : ℕ → ℝ) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ => (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * (t * (Real.log t) ^ 2)⁻¹)
      (Set.Ioc (2 : ℝ) x) volume ∧
    (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * (Real.log (n : ℝ))⁻¹) =
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n) * (Real.log x)⁻¹ +
        ∫ t in Set.Ioc (2 : ℝ) x,
          (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * (t * (Real.log t) ^ 2)⁻¹ := by
  let g : ℝ → ℝ := fun t => (t * (Real.log t) ^ 2)⁻¹
  have hg_int : IntegrableOn g (Set.Ioc (2 : ℝ) x) volume :=
    ((continuousOn_inv_mul_log_sq (by norm_num : (1 : ℝ) < 2)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  let f : ℕ → ℝ → ℝ := fun n =>
    (Set.Ici (n : ℝ)).indicator (fun t => a n * g t)
  have hf_int : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊, IntegrableOn (f n) (Set.Ioc (2 : ℝ) x) volume := by
    intro n _
    exact (hg_int.const_mul (a n)).indicator measurableSet_Ici
  have hsum_eq_on : ∀ t ∈ Set.Ioc (2 : ℝ) x,
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, f n t) =
        (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * g t := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hfl_le : ⌊t⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono ht.2
    rw [Finset.sum_mul]
    have h1 : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, f n t =
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, if n ≤ ⌊t⌋₊ then a n * g t else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [f]
      by_cases hnt : (n : ℝ) ≤ t
      · have hnt' : n ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht0).mpr hnt
        simp [Set.mem_Ici, hnt, hnt']
      · have hnt' : ¬ n ≤ ⌊t⌋₊ := fun h => hnt ((Nat.le_floor_iff ht0).mp h)
        simp [Set.mem_Ici, hnt, hnt']
    rw [h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hint_total : IntegrableOn (fun t : ℝ => (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * g t)
      (Set.Ioc (2 : ℝ) x) volume := by
    have hs : IntegrableOn (fun t => ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, f n t) (Set.Ioc (2 : ℝ) x) volume :=
      integrableOn_finset_sum_aux _ _ _ hf_int
    exact hs.congr_fun (fun t ht => hsum_eq_on t ht) measurableSet_Ioc
  refine ⟨hint_total, ?_⟩
  have hterm_int : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
      ∫ t in Set.Ioc (2 : ℝ) x, f n t =
        a n * ((Real.log (n : ℝ))⁻¹ - (Real.log x)⁻¹) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnx : (n : ℝ) ≤ x :=
      (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    dsimp [f]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hset : ∫ t in Set.Ioc (2 : ℝ) x ∩ Set.Ici (n : ℝ), a n * g t =
        ∫ t in Set.Ioc (n : ℝ) x, a n * g t := by
      by_cases hneq : n = 2
      · subst hneq
        have heq : Set.Ioc (2 : ℝ) x ∩ Set.Ici ((2 : ℕ) : ℝ) = Set.Ioc ((2 : ℕ) : ℝ) x := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Nat.cast_ofNat]
          constructor
          · intro h; exact h.1
          · intro h; exact ⟨h, h.1.le⟩
        rw [heq]
      · have h2lt : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
        have heq : Set.Ioc (2 : ℝ) x ∩ Set.Ici (n : ℝ) = Set.Icc (n : ℝ) x := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
          constructor
          · intro ⟨⟨_, htx⟩, hnt⟩; exact ⟨hnt, htx⟩
          · intro ⟨hnt, htx⟩; exact ⟨⟨lt_of_lt_of_le h2lt hnt, htx⟩, hnt⟩
        rw [heq, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hset, MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hnx,
      integral_inv_mul_log_sq (by linarith) hnx]
  have hswap : ∫ t in Set.Ioc (2 : ℝ) x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * g t =
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * ((Real.log (n : ℝ))⁻¹ - (Real.log x)⁻¹) := by
    calc ∫ t in Set.Ioc (2 : ℝ) x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * g t
        = ∫ t in Set.Ioc (2 : ℝ) x, ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, f n t :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => (hsum_eq_on t ht).symm
      _ = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, ∫ t in Set.Ioc (2 : ℝ) x, f n t :=
          setIntegral_finset_sum_aux _ _ _ hf_int
      _ = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * ((Real.log (n : ℝ))⁻¹ - (Real.log x)⁻¹) :=
          Finset.sum_congr rfl hterm_int
  rw [hswap]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

private lemma li2_abel_identity {x : ℝ} (hx : 2 ≤ x) :
    ChenCore.li2 x = x * (Real.log x)⁻¹ - 2 * (Real.log 2)⁻¹ +
      ∫ t in Set.Ioc (2 : ℝ) x, t * (t * (Real.log t) ^ 2)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ => u * (Real.log u)⁻¹)
        ((Real.log t)⁻¹ - t * (t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h := (hasDerivAt_id t).mul ((Real.hasDerivAt_log ht0).inv hlog)
    refine h.congr_deriv ?_
    dsimp only [id, Pi.inv_apply]
    field_simp
    ring
  have hi1 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 x :=
    (continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc hx
  have hi2 : IntervalIntegrable (fun u : ℝ => u * (u * (Real.log u) ^ 2)⁻¹) volume 2 x :=
    (continuousOn_id.mul (continuousOn_inv_mul_log_sq (by norm_num : (1 : ℝ) < 2))).intervalIntegrable_of_Icc hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, ← li2_eq_integral hx,
    intervalIntegral.integral_of_le hx] at hftc
  linarith

private lemma maxPrimeAPError_le_of_psi_bound {X : ℝ} (hX : 2 ≤ X) {q : ℕ} (hq : 1 ≤ q)
    {B : ℝ} (hB : 0 ≤ B)
    (hpsi : ∀ x ∈ Set.Icc (0 : ℝ) X, (OAI.LargePrimeGaps.endpointError x q : ℝ) ≤ B) :
    ChenCore.maxPrimeAPError X q ≤
      (2 / Real.log 2) * (B + Real.sqrt X * (Real.log X) ^ 2 / Real.log 2 + 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX0 : 0 ≤ X := by linarith
  have hq0 : q ≠ 0 := by omega
  have htot1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  let Mq : ℝ := B + Real.sqrt X * (Real.log X) ^ 2 / Real.log 2
  have hMq_nn : 0 ≤ Mq := by dsimp [Mq]; positivity
  have hne : (Set.image (fun x => ChenCore.primeAPError x q) (Set.Icc 0 X)).Nonempty :=
    ⟨ChenCore.primeAPError 0 q, 0, ⟨le_rfl, hX0⟩, rfl⟩
  unfold ChenCore.maxPrimeAPError
  refine csSup_le hne ?_
  rintro _ ⟨x, ⟨hx0, hxX⟩, rfl⟩
  dsimp only
  unfold ChenCore.primeAPError
  rw [dite_eq_right hq0]
  apply Finset.sup'_le
  intro c hc
  obtain ⟨hcr, hcop⟩ := Finset.mem_filter.mp hc
  have hclt : c < q := Finset.mem_range.mp hcr
  by_cases hx2 : x < 2
  · have hfl : ⌊x⌋₊ ≤ 1 := Nat.lt_succ_iff.mp ((Nat.floor_lt hx0).mpr hx2)
    have hcnt0 : ChenCore.primeAPCount x q c = 0 := by
      unfold ChenCore.primeAPCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      have hp1 : p = 1 := by
        have hI := Finset.mem_Icc.mp hp
        omega
      subst hp1
      intro h; exact Nat.not_prime_one h.1
    have hli0 : ChenCore.li2 x = 0 := by
      unfold ChenCore.li2
      rw [ite_eq_left hx2.le]
    rw [hcnt0, hli0]
    simp only [Nat.cast_zero, zero_div, sub_self, abs_zero]
    positivity
  · push Not at hx2
    let a : ℕ → ℝ := fun n => if n.Prime ∧ Nat.mod n q = c then Real.log (n : ℝ) else 0
    have htheta_eq : ∀ u : ℝ, (∑ n ∈ Finset.Icc 2 ⌊u⌋₊, a n) = thetaAP u q c := by
      intro u
      unfold thetaAP
      rw [Finset.sum_filter]
      have h1 : ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n = ∑ n ∈ Finset.Icc 2 ⌊u⌋₊, a n := by
        by_cases hu1 : 1 ≤ ⌊u⌋₊
        · have hsplit : Finset.Icc 1 ⌊u⌋₊ = insert 1 (Finset.Icc 2 ⌊u⌋₊) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          simp [a, Nat.not_prime_one]
        · have h0 : ⌊u⌋₊ = 0 := by omega
          simp [h0]
      exact h1.symm
    have hpi_eq : (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * (Real.log (n : ℝ))⁻¹) =
        (ChenCore.primeAPCount x q c : ℝ) := by
      unfold ChenCore.primeAPCount
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if n.Prime ∧ Nat.mod n q = c then (1 : ℝ) else 0) =
          ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (if n.Prime ∧ Nat.mod n q = c then (1 : ℝ) else 0) := by
        have hfl2 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
        have hsplit : Finset.Icc 1 ⌊x⌋₊ = insert 1 (Finset.Icc 2 ⌊x⌋₊) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp [Nat.not_prime_one]
      rw [Nat.cast_one] at *
      rw [h1]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      dsimp [a]
      split_ifs
      · exact mul_inv_cancel₀ hlogn
      · ring
    obtain ⟨hint_th, habel⟩ := abel_sum_log_inv a hx2
    rw [hpi_eq, htheta_eq x] at habel
    have hli := li2_abel_identity hx2
    have hint_t : IntegrableOn (fun t : ℝ => (t / (q.totient : ℝ)) * (t * (Real.log t) ^ 2)⁻¹)
        (Set.Ioc (2 : ℝ) x) volume := by
      have h1 : IntegrableOn (fun t : ℝ => t * (t * (Real.log t) ^ 2)⁻¹)
          (Set.Ioc (2 : ℝ) x) volume :=
        ((continuousOn_id.mul (continuousOn_inv_mul_log_sq (by norm_num : (1 : ℝ) < 2))).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have h2 : IntegrableOn (fun t : ℝ => (q.totient : ℝ)⁻¹ * (t * (t * (Real.log t) ^ 2)⁻¹))
          (Set.Ioc (2 : ℝ) x) volume := h1.const_mul ((q.totient : ℝ)⁻¹)
      exact IntegrableOn.congr_fun h2 (fun t _ => by ring) measurableSet_Ioc
    have hint_th' : IntegrableOn (fun t : ℝ => thetaAP t q c * (t * (Real.log t) ^ 2)⁻¹)
        (Set.Ioc (2 : ℝ) x) volume :=
      IntegrableOn.congr_fun hint_th (fun t _ => by rw [htheta_eq t]) measurableSet_Ioc
    have hdiff_id : (ChenCore.primeAPCount x q c : ℝ) - ChenCore.li2 x / (q.totient : ℝ) =
        (thetaAP x q c - x / (q.totient : ℝ)) * (Real.log x)⁻¹ +
        2 / ((q.totient : ℝ) * Real.log 2) +
        ∫ t in Set.Ioc (2 : ℝ) x,
          (thetaAP t q c - t / (q.totient : ℝ)) * (t * (Real.log t) ^ 2)⁻¹ := by
      have hsub_int :
          (∫ t in Set.Ioc (2 : ℝ) x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * (t * (Real.log t) ^ 2)⁻¹) -
          (∫ t in Set.Ioc (2 : ℝ) x, t * (t * (Real.log t) ^ 2)⁻¹) / (q.totient : ℝ) =
          ∫ t in Set.Ioc (2 : ℝ) x,
            (thetaAP t q c - t / (q.totient : ℝ)) * (t * (Real.log t) ^ 2)⁻¹ := by
        have h1 : ∫ t in Set.Ioc (2 : ℝ) x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n) * (t * (Real.log t) ^ 2)⁻¹ =
            ∫ t in Set.Ioc (2 : ℝ) x, thetaAP t q c * (t * (Real.log t) ^ 2)⁻¹ :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => by rw [htheta_eq t]
        have h2 : (∫ t in Set.Ioc (2 : ℝ) x, t * (t * (Real.log t) ^ 2)⁻¹) / (q.totient : ℝ) =
            ∫ t in Set.Ioc (2 : ℝ) x, (t / (q.totient : ℝ)) * (t * (Real.log t) ^ 2)⁻¹ := by
          rw [div_eq_inv_mul, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
        rw [h1, h2, ← MeasureTheory.integral_sub hint_th' hint_t]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
      rw [habel, hli]
      have h3 : (x * (Real.log x)⁻¹ - 2 * (Real.log 2)⁻¹ +
          ∫ t in Set.Ioc (2 : ℝ) x, t * (t * (Real.log t) ^ 2)⁻¹) / (q.totient : ℝ) =
          (x / (q.totient : ℝ)) * (Real.log x)⁻¹ - 2 / ((q.totient : ℝ) * Real.log 2) +
          (∫ t in Set.Ioc (2 : ℝ) x, t * (t * (Real.log t) ^ 2)⁻¹) / (q.totient : ℝ) := by
        ring
      rw [h3]
      linarith [hsub_int]
    have htheta_err : ∀ t ∈ Set.Icc (0 : ℝ) X, |thetaAP t q c - t / (q.totient : ℝ)| ≤ Mq := by
      intro t ht
      have h1 := abs_psiAP_sub_thetaAP_le hX ht.1 ht.2 q c
      have h2 := (abs_psiAP_sub_le_endpointError t hclt hcop).trans (hpsi t ht)
      have htri : |thetaAP t q c - t / (q.totient : ℝ)| ≤
          |psiAP t q c - thetaAP t q c| + |psiAP t q c - t / (q.totient : ℝ)| := by
        have hsub : thetaAP t q c - t / (q.totient : ℝ) =
            -(psiAP t q c - thetaAP t q c) + (psiAP t q c - t / (q.totient : ℝ)) := by ring
        rw [hsub]
        calc |-(psiAP t q c - thetaAP t q c) + (psiAP t q c - t / (q.totient : ℝ))|
            ≤ |-(psiAP t q c - thetaAP t q c)| + |psiAP t q c - t / (q.totient : ℝ)| :=
              abs_add_le _ _
          _ = |psiAP t q c - thetaAP t q c| + |psiAP t q c - t / (q.totient : ℝ)| := by
              rw [abs_neg]
      dsimp [Mq]
      linarith
    have hterm1 : |(thetaAP x q c - x / (q.totient : ℝ)) * (Real.log x)⁻¹| ≤ Mq / Real.log 2 := by
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlogx_pos.le), div_eq_mul_inv]
      refine mul_le_mul (htheta_err x ⟨hx0, hxX⟩) ?_ (by positivity) hMq_nn
      exact inv_anti₀ hlog2_pos (Real.log_le_log (by norm_num) hx2)
    have hterm2 : |2 / ((q.totient : ℝ) * Real.log 2)| ≤ 2 / Real.log 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) hlog2_pos
        (by nlinarith : Real.log 2 ≤ (q.totient : ℝ) * Real.log 2)
    have hterm3 : |∫ t in Set.Ioc (2 : ℝ) x,
        (thetaAP t q c - t / (q.totient : ℝ)) * (t * (Real.log t) ^ 2)⁻¹| ≤ Mq / Real.log 2 := by
      have hg_int : IntegrableOn (fun t : ℝ => Mq * (t * (Real.log t) ^ 2)⁻¹)
          (Set.Ioc (2 : ℝ) x) volume :=
        (((continuousOn_inv_mul_log_sq (by norm_num : (1 : ℝ) < 2)).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self).const_mul Mq
      have hnorm : ‖∫ t in Set.Ioc (2 : ℝ) x,
          (thetaAP t q c - t / (q.totient : ℝ)) * (t * (Real.log t) ^ 2)⁻¹‖ ≤
          ∫ t in Set.Ioc (2 : ℝ) x, Mq * (t * (Real.log t) ^ 2)⁻¹ := by
        refine MeasureTheory.norm_integral_le_of_norm_le hg_int ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        have ht1 : 1 < t := by linarith [ht.1]
        have hg_nn : 0 ≤ (t * (Real.log t) ^ 2)⁻¹ := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nn]
        exact mul_le_mul_of_nonneg_right (htheta_err t ⟨by linarith [ht.1], ht.2.trans hxX⟩) hg_nn
      rw [← Real.norm_eq_abs]
      refine hnorm.trans ?_
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hx2,
        integral_inv_mul_log_sq (by norm_num : (1 : ℝ) < 2) hx2, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hMq_nn
      have : 0 ≤ (Real.log x)⁻¹ := inv_nonneg.mpr (Real.log_pos (by linarith)).le
      linarith
    rw [hdiff_id]
    have htri : |(thetaAP x q c - x / (q.totient : ℝ)) * (Real.log x)⁻¹ +
        2 / ((q.totient : ℝ) * Real.log 2) +
        ∫ t in Set.Ioc (2 : ℝ) x,
          (thetaAP t q c - t / (q.totient : ℝ)) * (t * (Real.log t) ^ 2)⁻¹| ≤
        |(thetaAP x q c - x / (q.totient : ℝ)) * (Real.log x)⁻¹| +
        |2 / ((q.totient : ℝ) * Real.log 2)| +
        |∫ t in Set.Ioc (2 : ℝ) x,
          (thetaAP t q c - t / (q.totient : ℝ)) * (t * (Real.log t) ^ 2)⁻¹| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hsum_eq : Mq / Real.log 2 + 2 / Real.log 2 + Mq / Real.log 2 =
        (2 / Real.log 2) * (Mq + 1) := by ring
    linarith

/-! ### 4. Unweighted and `τ(q)^j`-weighted maximal-endpoint prime BV, plus PNT -/

private lemma max_prime_bv_unweighted {σ A : ℝ} (hσ0 : 0 < σ) (hσ : σ < 1 / 2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, ChenCore.maxPrimeAPError X q ≤
        C * X * (Real.log X) ^ (-A) := by
  obtain ⟨C₁, hC₁, hgrid⟩ := grid_psi_bv hσ0 hσ hA
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (2 / Real.log 2) * (C₁ + 1 / Real.log 2 + 1)
  refine ⟨C, by positivity, ?_⟩
  have hlog_pow1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 2) (sub_pos.mpr hσ)
  have hlog_pow2 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A (by linarith : 0 < 1 - σ)
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1), hgrid, hlog_pow1, hlog_pow2]
    with X hXe ⟨K, hK1, hKsum⟩ hL1 hL2
  have hX2 : 2 ≤ X := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans hXe
  have hXpos : 0 < X := by linarith
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) hXe
    rwa [Real.log_exp] at h
  have hlogX_pos : 0 < Real.log X := by linarith
  have hterm : ∀ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊,
      ChenCore.maxPrimeAPError X q ≤
        (2 / Real.log 2) * (gridPsiBound X K q + Real.sqrt X * (Real.log X) ^ 2 / Real.log 2 + 1) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    exact maxPrimeAPError_le_of_psi_bound hX2 hq1 (gridPsiBound_nonneg hXpos.le K q)
      (fun x hx => endpointError_le_gridPsiBound hXpos hK1 hx.1 hx.2 hq1)
  have hfl_le : (⌊X ^ σ⌋₊ : ℝ) ≤ X ^ σ := Nat.floor_le (by positivity)
  have hsq : Real.sqrt X = X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow X
  have hp1 : (⌊X ^ σ⌋₊ : ℝ) * (Real.sqrt X * (Real.log X) ^ 2 / Real.log 2) ≤
      (1 / Real.log 2) * X * (Real.log X) ^ (-A) := by
    have h1 : X ^ σ * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 ≤ X * (Real.log X) ^ (-A) := by
      have hprod : X ^ σ * X ^ (1 / 2 : ℝ) * (Real.log X) ^ (A + 2) ≤ X := by
        calc X ^ σ * X ^ (1 / 2 : ℝ) * (Real.log X) ^ (A + 2)
            ≤ X ^ σ * X ^ (1 / 2 : ℝ) * X ^ (1 / 2 - σ) :=
              mul_le_mul_of_nonneg_left hL1 (by positivity)
          _ = X ^ (σ + 1 / 2 + (1 / 2 - σ)) := by
              rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
          _ = X := by
              have hexp : σ + 1 / 2 + (1 / 2 - σ) = 1 := by ring
              rw [hexp, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hlogX_pos.le (-A))
      have hlog_simp : (Real.log X) ^ (A + 2) * (Real.log X) ^ (-A) = (Real.log X) ^ 2 := by
        rw [← Real.rpow_add hlogX_pos, show A + 2 + -A = (2 : ℝ) by ring, Real.rpow_two]
      linarith [show X ^ σ * X ^ (1 / 2 : ℝ) * (Real.log X) ^ (A + 2) * (Real.log X) ^ (-A) =
          X ^ σ * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 by rw [mul_assoc, hlog_simp]]
    calc (⌊X ^ σ⌋₊ : ℝ) * (Real.sqrt X * (Real.log X) ^ 2 / Real.log 2)
        ≤ X ^ σ * (X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 / Real.log 2) := by
          rw [hsq]
          exact mul_le_mul_of_nonneg_right hfl_le (by positivity)
      _ = (X ^ σ * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) / Real.log 2 := by ring
      _ ≤ (X * (Real.log X) ^ (-A)) / Real.log 2 := div_le_div_of_nonneg_right h1 hlog2_pos.le
      _ = (1 / Real.log 2) * X * (Real.log X) ^ (-A) := by ring
  have hp2 : (⌊X ^ σ⌋₊ : ℝ) ≤ X * (Real.log X) ^ (-A) := by
    have hprod : X ^ σ * (Real.log X) ^ A ≤ X := by
      calc X ^ σ * (Real.log X) ^ A
          ≤ X ^ σ * X ^ (1 - σ) := mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ = X ^ (σ + (1 - σ)) := (Real.rpow_add hXpos _ _).symm
        _ = X := by rw [show σ + (1 - σ) = 1 by ring, Real.rpow_one]
    have h1 : X ^ σ ≤ X * (Real.log X) ^ (-A) := by
      rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos A)]
      exact hprod
    exact hfl_le.trans h1
  calc ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, ChenCore.maxPrimeAPError X q
      ≤ ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊,
          (2 / Real.log 2) * (gridPsiBound X K q + Real.sqrt X * (Real.log X) ^ 2 / Real.log 2 + 1) :=
        Finset.sum_le_sum hterm
    _ = (2 / Real.log 2) *
          ((∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, gridPsiBound X K q) +
           (⌊X ^ σ⌋₊ : ℝ) * (Real.sqrt X * (Real.log X) ^ 2 / Real.log 2) +
           (⌊X ^ σ⌋₊ : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.sum_const]
        simp [nsmul_eq_mul]
    _ ≤ (2 / Real.log 2) *
          (C₁ * X * (Real.log X) ^ (-A) +
           (1 / Real.log 2) * X * (Real.log X) ^ (-A) +
           X * (Real.log X) ^ (-A)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = C * X * (Real.log X) ^ (-A) := by dsimp [C]; ring

/-- Weighted maximal-endpoint Bombieri-Vinogradov theorem for primes in arithmetic progressions
with arbitrary divisor-power weight `τ(q)^j`, valid for any fixed `σ < 1 / 2`, `j : ℕ`, `A > 0`. -/
theorem max_prime_bv_weighted (σ : ℝ) (hσ : σ < 1 / 2) (j : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊,
        ((q.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError X q ≤
        C * X * (Real.log X) ^ (-A) := by
  let σ' : ℝ := max σ (1 / 4)
  have hσ'0 : 0 < σ' := lt_of_lt_of_le (by norm_num) (le_max_right σ (1 / 4))
  have hσ'_lt : σ' < 1 / 2 := max_lt hσ (by norm_num)
  have hσ_le : σ ≤ σ' := le_max_left σ (1 / 4)
  let p : ℕ := 2 ^ (2 * j) + 1
  let A₁ : ℝ := 2 * A + (p : ℝ)
  have hA₁ : 0 < A₁ := by dsimp [A₁, p]; positivity
  obtain ⟨C₁, hC₁, hBV⟩ := max_prime_bv_unweighted hσ'0 hσ'_lt hA₁
  let C₂ : ℝ := C₁ * (6 * (2 : ℝ) ^ p)
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨Real.sqrt C₂, Real.sqrt_pos.mpr hC₂, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1), hBV] with X hXe hBVX
  have hX2 : 2 ≤ X := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans hXe
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) hXe
    rwa [Real.log_exp] at h
  have hlogX_pos : 0 < Real.log X := by linarith
  let Q : ℕ := ⌊X ^ σ'⌋₊
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hX1 hσ'0.le)
  have hQleX : (Q : ℝ) ≤ X :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hX1 (by linarith))
  have hsub : Finset.Icc 1 ⌊X ^ σ⌋₊ ⊆ Finset.Icc 1 Q :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 hσ_le))
  have hsum_mono :
      ∑ q ∈ Finset.Icc 1 ⌊X ^ σ⌋₊, ((q.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError X q ≤
      ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError X q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => mul_nonneg (by positivity) (maxPrimeAPError_nonneg X q))
  have hcs :
      (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError X q) ^ 2 ≤
      (∑ q ∈ Finset.Icc 1 Q, ChenCore.maxPrimeAPError X q) *
      (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * j)) * ChenCore.maxPrimeAPError X q) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q)
      (fun q => Real.sqrt (ChenCore.maxPrimeAPError X q))
      (fun q => ((q.divisors.card : ℝ) ^ j) * Real.sqrt (ChenCore.maxPrimeAPError X q))
    have h1 : ∑ q ∈ Finset.Icc 1 Q,
        Real.sqrt (ChenCore.maxPrimeAPError X q) *
          (((q.divisors.card : ℝ) ^ j) * Real.sqrt (ChenCore.maxPrimeAPError X q)) =
        ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError X q := by
      refine Finset.sum_congr rfl fun q _ => ?_
      have hsq := Real.mul_self_sqrt (maxPrimeAPError_nonneg X q)
      calc Real.sqrt (ChenCore.maxPrimeAPError X q) *
            (((q.divisors.card : ℝ) ^ j) * Real.sqrt (ChenCore.maxPrimeAPError X q))
          = ((q.divisors.card : ℝ) ^ j) *
              (Real.sqrt (ChenCore.maxPrimeAPError X q) * Real.sqrt (ChenCore.maxPrimeAPError X q)) := by ring
        _ = ((q.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError X q := by rw [hsq]
    have h2 : ∑ q ∈ Finset.Icc 1 Q, Real.sqrt (ChenCore.maxPrimeAPError X q) ^ 2 =
        ∑ q ∈ Finset.Icc 1 Q, ChenCore.maxPrimeAPError X q :=
      Finset.sum_congr rfl fun q _ => Real.sq_sqrt (maxPrimeAPError_nonneg X q)
    have h3 : ∑ q ∈ Finset.Icc 1 Q,
        (((q.divisors.card : ℝ) ^ j) * Real.sqrt (ChenCore.maxPrimeAPError X q)) ^ 2 =
        ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * j)) * ChenCore.maxPrimeAPError X q := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_pow, Real.sq_sqrt (maxPrimeAPError_nonneg X q), ← pow_mul, mul_comm j 2]
    rwa [h1, h2, h3] at h
  have hsecond :
      ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * j)) * ChenCore.maxPrimeAPError X q ≤
      6 * (2 : ℝ) ^ p * X * (Real.log X) ^ (p : ℝ) := by
    have h1 :
        ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * j)) * ChenCore.maxPrimeAPError X q ≤
        (6 * X * (1 + Real.log X)) *
          ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * j)) / (q : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqX : (q : ℝ) ≤ X :=
        (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ (Q : ℝ)).trans hQleX
      have hpt := maxPrimeAPError_le_pointwise hX2 hq1 hqX
      calc ((q.divisors.card : ℝ) ^ (2 * j)) * ChenCore.maxPrimeAPError X q
          ≤ ((q.divisors.card : ℝ) ^ (2 * j)) * (6 * X * (1 + Real.log X) / (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hpt (by positivity)
        _ = 6 * X * (1 + Real.log X) * (((q.divisors.card : ℝ) ^ (2 * j)) / (q : ℝ)) := by ring
    have h2 : ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * j)) / (q : ℝ) ≤
        (2 * Real.log X) ^ (2 ^ (2 * j)) := by
      have hdiv := ExceptionalModuli.sum_divisors_pow_div_le (2 * j) Q hQ1
      have hlogQ : 1 + Real.log (Q : ℝ) ≤ 2 * Real.log X := by
        have hl := Real.log_le_log (by exact_mod_cast hQ1) hQleX
        linarith
      have hlogQ_nn : 0 ≤ 1 + Real.log (Q : ℝ) := by
        have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        linarith [Real.log_nonneg this]
      exact hdiv.trans (pow_le_pow_left₀ hlogQ_nn hlogQ _)
    calc ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * j)) * ChenCore.maxPrimeAPError X q
        ≤ (6 * X * (1 + Real.log X)) * (2 * Real.log X) ^ (2 ^ (2 * j)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ (6 * X * (2 * Real.log X)) * (2 * Real.log X) ^ (2 ^ (2 * j)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      _ = 6 * X * ((2 * Real.log X) ^ p) := by
          dsimp [p]; rw [pow_succ]; ring
      _ = 6 * (2 : ℝ) ^ p * X * (Real.log X) ^ (p : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (Real.log X) p]; ring
  have hsq_bound :
      (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError X q) ^ 2 ≤
      (Real.sqrt C₂ * X * (Real.log X) ^ (-A)) ^ 2 := by
    have hfirst_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, ChenCore.maxPrimeAPError X q :=
      Finset.sum_nonneg fun q _ => maxPrimeAPError_nonneg X q
    have hsecond_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q,
        ((q.divisors.card : ℝ) ^ (2 * j)) * ChenCore.maxPrimeAPError X q :=
      Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) (maxPrimeAPError_nonneg X q)
    calc (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError X q) ^ 2
        ≤ (∑ q ∈ Finset.Icc 1 Q, ChenCore.maxPrimeAPError X q) *
          (∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ (2 * j)) * ChenCore.maxPrimeAPError X q) := hcs
      _ ≤ (C₁ * X * (Real.log X) ^ (-A₁)) * (6 * (2 : ℝ) ^ p * X * (Real.log X) ^ (p : ℝ)) :=
          mul_le_mul hBVX hsecond hsecond_nn (by positivity)
      _ = C₂ * X ^ 2 * ((Real.log X) ^ (-A₁) * (Real.log X) ^ (p : ℝ)) := by
          dsimp [C₂]; ring
      _ = C₂ * X ^ 2 * (Real.log X) ^ (-(2 * A)) := by
          rw [← Real.rpow_add hlogX_pos]
          congr 2; dsimp [A₁]; ring
      _ = (Real.sqrt C₂ * X * (Real.log X) ^ (-A)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hC₂.le, ← Real.rpow_natCast ((Real.log X) ^ (-A)) 2,
            ← Real.rpow_mul hlogX_pos.le]
          congr 2; push_cast; ring
  have hQ_le :
      ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError X q ≤
      Real.sqrt C₂ * X * (Real.log X) ^ (-A) := by
    have hrhs_nn : 0 ≤ Real.sqrt C₂ * X * (Real.log X) ^ (-A) := by positivity
    nlinarith [sq_nonneg ((∑ q ∈ Finset.Icc 1 Q,
        ((q.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError X q) -
        Real.sqrt C₂ * X * (Real.log X) ^ (-A))]
  exact hsum_mono.trans hQ_le

/-- Prime Number Theorem with arbitrary logarithmic error against `ChenCore.li2`,
obtained as the `q = 1` specialization of `max_prime_bv_weighted`. -/
theorem pnt_li2_error (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      |(((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ) - ChenCore.li2 X| ≤
        C * X * (Real.log X) ^ (-A) := by
  obtain ⟨C, hC, hBV⟩ := max_prime_bv_weighted (1 / 4 : ℝ) (by norm_num) 0 A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hBV] with X hX1 hBVX
  have hQ1 : 1 ≤ ⌊X ^ (1 / 4 : ℝ)⌋₊ :=
    Nat.le_floor (by simpa using Real.one_le_rpow hX1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 ⌊X ^ (1 / 4 : ℝ)⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, hQ1⟩
  have hcnt : ChenCore.primeAPCount X 1 0 = ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).card := by
    unfold ChenCore.primeAPCount
    congr 1
    ext p
    have hmod1 : Nat.mod p 1 = 0 := by change p % 1 = 0; exact Nat.mod_one p
    simp [hmod1]
  have herr : |(((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ) - ChenCore.li2 X| ≤
      ChenCore.maxPrimeAPError X 1 := by
    have h1 := abs_primeAPCount_sub_li2_le_max (X := X) (x := X) (by linarith) le_rfl
      (by decide : 0 < 1) (Nat.coprime_one_right 0)
    rw [hcnt, Nat.totient_one, Nat.cast_one, div_one] at h1
    exact h1
  have hsingle : ChenCore.maxPrimeAPError X 1 ≤
      ∑ q ∈ Finset.Icc 1 ⌊X ^ (1 / 4 : ℝ)⌋₊,
        ((q.divisors.card : ℝ) ^ 0) * ChenCore.maxPrimeAPError X q := by
    have h1 := Finset.single_le_sum
      (f := fun q => ((q.divisors.card : ℝ) ^ 0) * ChenCore.maxPrimeAPError X q)
      (fun q _ => mul_nonneg (by positivity) (maxPrimeAPError_nonneg X q)) hmem
    simpa using h1
  exact (herr.trans hsingle).trans hBVX

end PrimeBV
