import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ConvBVAux
import Conjectures.TwinPrimes.UnconditionalShort

open Finset Filter
open scoped BigOperators Classical

namespace ConvBV

/-! ### 1. Per-`t` small-conductor and dyadic large-conductor bounds -/

private noncomputable def primPairSum (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ) (t j r : ℕ) : ℝ :=
  (((r.divisors.card : ℝ) ^ j) / (r.totient : ℝ)) *
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
      ‖maskSumA I t ψ‖ * ‖maskSumB K b t ψ‖

private lemma primPairSum_nonneg (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ) (t j r : ℕ) :
    0 ≤ primPairSum I K b t j r := by
  unfold primPairSum
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma small_conductor_per_t
    {N M₁ M₂ M K t Q R₀ j p_t : ℕ} {b : ℕ → ℝ}
    {η C_len C_b B A A_small CBV X₀ : ℝ}
    (hη : 0 < η) (hClen : 0 < C_len) (hCb : 0 ≤ C_b) (hCBV : 0 < CBV) (hB_pos : 0 < B)
    (hAsmall_pos : 0 < A_small) (hAsmall_ge : A + B + (p_t : ℝ) ≤ A_small)
    (hNpos : (0 : ℝ) < (N : ℝ)) (hlogN_ge2 : 2 ≤ Real.log (N : ℝ))
    (hNη : max X₀ 2 ≤ (N : ℝ) ^ η)
    (hLR0 : (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) ^ (η / 4))
    (hLsm2 : (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1 + B * ((j : ℝ) + 1)) ≤ (N : ℝ) ^ η)
    (hX₀ : ∀ X : ℝ, X₀ ≤ X →
      ∑ r ∈ Finset.Icc 1 ⌊X ^ (1 / 4 : ℝ)⌋₊,
        ((r.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError X r ≤
        CBV * X * (Real.log X) ^ (-A_small))
    (ht1 : 1 ≤ t) (htN : (t : ℝ) ≤ (N : ℝ))
    (hR0_le : (R₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ B)
    (hM12 : M₁ ≤ M₂) (hM₂ : M₂ ≤ M)
    (hM₁_or : M₁ = 0 ∨ (N : ℝ) ^ η ≤ (M₁ : ℝ))
    (hM₂_ge : (N : ℝ) ^ η ≤ (M₂ : ℝ))
    (hK_le : (K : ℝ) ≤ C_len * (N : ℝ) ^ (1 - η))
    (hMK_le : (M : ℝ) * (K : ℝ) ≤ C_len * (N : ℝ))
    (hb : ∀ n ∈ Finset.Icc 1 K, |b n| ≤ C_b) :
    ∑ r ∈ (Finset.Icc 1 Q).filter (fun r => r ≤ R₀), primPairSum (Finset.Ioc M₁ M₂) K b t j r ≤
      (2 * C_b * C_len * CBV * η ^ (-A_small) + C_b * C_len / Real.log 2) *
        (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogt_le : Real.log (t : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast ht1) htN
  have hsub_R0 : (Finset.Icc 1 Q).filter (fun r => r ≤ R₀) ⊆ Finset.Icc 1 R₀ := by
    intro r hr
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1,
      (Finset.mem_filter.mp hr).2⟩
  have h1 : ∑ r ∈ (Finset.Icc 1 Q).filter (fun r => r ≤ R₀), primPairSum (Finset.Ioc M₁ M₂) K b t j r ≤
      ∑ r ∈ Finset.Icc 1 R₀, primPairSum (Finset.Ioc M₁ M₂) K b t j r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_R0 (fun r _ _ => primPairSum_nonneg _ _ _ _ _ _)
  have hterm_small : ∀ r ∈ Finset.Icc 1 R₀,
      primPairSum (Finset.Ioc M₁ M₂) K b t j r ≤
        C_b * (K : ℝ) *
          ((R₀ : ℝ) * ((r.divisors.card : ℝ) ^ j) *
            (ChenCore.primeAPError (M₂ : ℝ) r +
              if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
          ((r.divisors.card : ℝ) ^ j) * (Real.log (N : ℝ) / Real.log 2)) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrR0 : r ≤ R₀ := (Finset.mem_Icc.mp hr).2
    have hphi_pos : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
    have hphi_le : (r.totient : ℝ) ≤ (R₀ : ℝ) := by
      exact_mod_cast (Nat.totient_le r).trans hrR0
    have hcard_char :
        (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)).card : ℝ) ≤ (r.totient : ℝ) := by
      have hc1 : ((Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)).card ≤
          Fintype.card (DirichletCharacter ℂ r) := Finset.card_filter_le _ _
      have hnc : Nat.card (DirichletCharacter ℂ r) = r.totient := by
        have : NeZero r := ⟨by omega⟩
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
      have hc2 : Fintype.card (DirichletCharacter ℂ r) = r.totient := by
        rwa [Nat.card_eq_fintype_card] at hnc
      exact_mod_cast hc1.trans hc2.le
    have herr_nn : 0 ≤ ChenCore.primeAPError (M₂ : ℝ) r +
        if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r := by
      have h1' := ChenCore.primeAPError_nonneg (M₂ : ℝ) r
      have h2' : 0 ≤ (if M₁ = 0 then (0 : ℝ) else ChenCore.primeAPError (M₁ : ℝ) r) := by
        split_ifs
        · exact le_rfl
        · exact ChenCore.primeAPError_nonneg _ _
      linarith
    have hE_nn : 0 ≤ (r.totient : ℝ) *
        (ChenCore.primeAPError (M₂ : ℝ) r +
          if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
        Real.log (N : ℝ) / Real.log 2 :=
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) herr_nn) (by positivity))
    have hinner_le :
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
            (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖ ≤
        (r.totient : ℝ) *
          (((r.totient : ℝ) *
              (ChenCore.primeAPError (M₂ : ℝ) r +
                if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
            Real.log (N : ℝ) / Real.log 2) * (C_b * (K : ℝ))) := by
      calc ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖
          ≤ ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            (((r.totient : ℝ) *
                (ChenCore.primeAPError (M₂ : ℝ) r +
                  if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
              Real.log (N : ℝ) / Real.log 2) * (C_b * (K : ℝ))) := by
            refine Finset.sum_le_sum fun ψ hψ => ?_
            have hψne : ψ ≠ 1 := (Finset.mem_filter.mp hψ).2.2
            have hA := norm_maskSumA_Ioc_le M₁ M₂ ht1 hr1 hψne
            have hA' : ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ ≤
                (r.totient : ℝ) *
                  (ChenCore.primeAPError (M₂ : ℝ) r +
                    if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
                Real.log (N : ℝ) / Real.log 2 := by
              have hlt := div_le_div_of_nonneg_right hlogt_le hlog2_pos.le
              linarith
            exact mul_le_mul hA' (norm_maskSumB_le K b t hCb hb ψ) (norm_nonneg _) hE_nn
        _ = (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)).card : ℝ) *
            (((r.totient : ℝ) *
                (ChenCore.primeAPError (M₂ : ℝ) r +
                  if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
              Real.log (N : ℝ) / Real.log 2) * (C_b * (K : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r.totient : ℝ) *
            (((r.totient : ℝ) *
                (ChenCore.primeAPError (M₂ : ℝ) r +
                  if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
              Real.log (N : ℝ) / Real.log 2) * (C_b * (K : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_char (mul_nonneg hE_nn (by positivity))
    unfold primPairSum
    calc (((r.divisors.card : ℝ) ^ j) / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖
        ≤ (((r.divisors.card : ℝ) ^ j) / (r.totient : ℝ)) *
          ((r.totient : ℝ) *
            (((r.totient : ℝ) *
                (ChenCore.primeAPError (M₂ : ℝ) r +
                  if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
              Real.log (N : ℝ) / Real.log 2) * (C_b * (K : ℝ)))) :=
          mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ = C_b * (K : ℝ) *
          ((r.totient : ℝ) * ((r.divisors.card : ℝ) ^ j) *
            (ChenCore.primeAPError (M₂ : ℝ) r +
              if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
          ((r.divisors.card : ℝ) ^ j) * (Real.log (N : ℝ) / Real.log 2)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hphi_pos.ne']
          ring
      _ ≤ C_b * (K : ℝ) *
          ((R₀ : ℝ) * ((r.divisors.card : ℝ) ^ j) *
            (ChenCore.primeAPError (M₂ : ℝ) r +
              if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
          ((r.divisors.card : ℝ) ^ j) * (Real.log (N : ℝ) / Real.log 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle' := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hphi_le (by positivity : 0 ≤ (r.divisors.card : ℝ) ^ j))
            herr_nn
          linarith
  have hBV_for : ∀ Y : ℕ, (N : ℝ) ^ η ≤ (Y : ℝ) → Y ≤ M →
      ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j) * ChenCore.primeAPError (Y : ℝ) r ≤
      CBV * η ^ (-A_small) * (M : ℝ) * (Real.log (N : ℝ)) ^ (-A_small) := by
    intro Y hYη hYM
    have hYX0 : X₀ ≤ (Y : ℝ) := (le_max_left X₀ 2).trans (hNη.trans hYη)
    have hY2 : (2 : ℝ) ≤ (Y : ℝ) := (le_max_right X₀ 2).trans (hNη.trans hYη)
    have hR0_le_Y14 : (R₀ : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
      calc (R₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ B := hR0_le
        _ ≤ (N : ℝ) ^ (η / 4) := hLR0
        _ = ((N : ℝ) ^ η) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; ring
        _ ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hYη (by norm_num)
    have hsubY : Finset.Icc 1 R₀ ⊆ Finset.Icc 1 ⌊(Y : ℝ) ^ (1 / 4 : ℝ)⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.le_floor hR0_le_Y14)
    have hlogY : η * Real.log (N : ℝ) ≤ Real.log (Y : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos η) hYη
      rwa [Real.log_rpow hNpos] at h
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
    have hlog_inv : (Real.log (Y : ℝ)) ^ (-A_small) ≤
        η ^ (-A_small) * (Real.log (N : ℝ)) ^ (-A_small) := by
      rw [Real.rpow_neg hlogY_pos.le, Real.rpow_neg hη.le, Real.rpow_neg hlogN_pos.le,
        ← mul_inv, ← Real.mul_rpow hη.le hlogN_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlogY hAsmall_pos.le)
    calc ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j) * ChenCore.primeAPError (Y : ℝ) r
        ≤ ∑ r ∈ Finset.Icc 1 R₀,
            ((r.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError (Y : ℝ) r := by
          refine Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left
              (PrimeBV.primeAPError_le_maxPrimeAPError (by positivity) le_rfl r) (by positivity)
      _ ≤ ∑ r ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ (1 / 4 : ℝ)⌋₊,
            ((r.divisors.card : ℝ) ^ j) * ChenCore.maxPrimeAPError (Y : ℝ) r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubY
            (fun r _ _ => mul_nonneg (by positivity) (PrimeBV.maxPrimeAPError_nonneg _ _))
      _ ≤ CBV * (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-A_small) := hX₀ (Y : ℝ) hYX0
      _ ≤ CBV * (M : ℝ) * (η ^ (-A_small) * (Real.log (N : ℝ)) ^ (-A_small)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hYM) hCBV.le)
            hlog_inv (by positivity) (by positivity)
      _ = CBV * η ^ (-A_small) * (M : ℝ) * (Real.log (N : ℝ)) ^ (-A_small) := by ring
  have hpartA :
      C_b * (K : ℝ) * (R₀ : ℝ) *
        ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j) *
          (ChenCore.primeAPError (M₂ : ℝ) r +
            if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) ≤
      2 * C_b * C_len * CBV * η ^ (-A_small) *
        (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) := by
    have hM2_sum := hBV_for M₂ hM₂_ge hM₂
    have hM1_sum :
        ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j) *
          (if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) ≤
        CBV * η ^ (-A_small) * (M : ℝ) * (Real.log (N : ℝ)) ^ (-A_small) := by
      rcases hM₁_or with rfl | hM1_ge
      · simp only [↓reduceIte, mul_zero, Finset.sum_const_zero]
        positivity
      · have hM1_ne : M₁ ≠ 0 := by
          intro h0; subst h0
          have : (2 : ℝ) ≤ (0 : ℝ) := (le_max_right X₀ 2).trans (hNη.trans (by simpa using hM1_ge))
          linarith
        simp_rw [ite_eq_right hM1_ne]
        exact hBV_for M₁ hM1_ge (hM12.trans hM₂)
    have hboth :
        ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j) *
          (ChenCore.primeAPError (M₂ : ℝ) r +
            if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) ≤
        2 * CBV * η ^ (-A_small) * (M : ℝ) * (Real.log (N : ℝ)) ^ (-A_small) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      linarith
    have hlog_comb : (Real.log (N : ℝ)) ^ B * (Real.log (N : ℝ)) ^ (-A_small) ≤
        (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) := by
      rw [← Real.rpow_add hlogN_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc C_b * (K : ℝ) * (R₀ : ℝ) *
          ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j) *
            (ChenCore.primeAPError (M₂ : ℝ) r +
              if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r)
        ≤ C_b * (K : ℝ) * ((Real.log (N : ℝ)) ^ B) *
          (2 * CBV * η ^ (-A_small) * (M : ℝ) * (Real.log (N : ℝ)) ^ (-A_small)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR0_le (by positivity)) hboth
            (Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (by
              have := ChenCore.primeAPError_nonneg (M₂ : ℝ) r
              split_ifs <;> linarith [ChenCore.primeAPError_nonneg (M₁ : ℝ) r]))
            (by positivity)
      _ = 2 * C_b * ((M : ℝ) * (K : ℝ)) * CBV * η ^ (-A_small) *
          ((Real.log (N : ℝ)) ^ B * (Real.log (N : ℝ)) ^ (-A_small)) := by ring
      _ ≤ 2 * C_b * (C_len * (N : ℝ)) * CBV * η ^ (-A_small) *
          (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hMK_le (by positivity)) hCBV.le) (by positivity))
            hlog_comb (by positivity) (by positivity)
      _ = 2 * C_b * C_len * CBV * η ^ (-A_small) *
            (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) := by ring
  have hpartB :
      C_b * (K : ℝ) * (Real.log (N : ℝ) / Real.log 2) *
        ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j) ≤
      (C_b * C_len / Real.log 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) := by
    have htau_sum : ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j) ≤
        (Real.log (N : ℝ)) ^ (B * ((j : ℝ) + 1)) := by
      have h1' : ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j) ≤
          (R₀ : ℝ) ^ (j + 1) := by
        calc ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j)
            ≤ ∑ _r ∈ Finset.Icc 1 R₀, ((R₀ : ℝ) ^ j) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              have hrR0 : r ≤ R₀ := (Finset.mem_Icc.mp hr).2
              have hdiv_le : r.divisors.card ≤ r := by
                have hsub : r.divisors ⊆ Finset.Icc 1 r := fun d hd =>
                  Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
                    Nat.le_of_dvd hr1 (Nat.dvd_of_mem_divisors hd)⟩
                exact (Finset.card_le_card hsub).trans (by simp)
              exact pow_le_pow_left₀ (by positivity)
                (by exact_mod_cast hdiv_le.trans hrR0) j
          _ = (R₀ : ℝ) ^ (j + 1) := by simp [Finset.sum_const, nsmul_eq_mul, pow_succ']
      calc ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j)
          ≤ (R₀ : ℝ) ^ (j + 1) := h1'
        _ ≤ ((Real.log (N : ℝ)) ^ B) ^ (j + 1) := pow_le_pow_left₀ (by positivity) hR0_le _
        _ = (Real.log (N : ℝ)) ^ (B * ((j : ℝ) + 1)) := by
            rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ B), ← Real.rpow_mul hlogN_pos.le]
            congr 1; push_cast; ring
    have hpow_eat : (N : ℝ) ^ (1 - η) *
        (Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (B * ((j : ℝ) + 1))) ≤
        (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) := by
      have hl1 : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (B * ((j : ℝ) + 1)) =
          (Real.log (N : ℝ)) ^ (1 + B * ((j : ℝ) + 1)) := by
        rw [← Real.rpow_one_add' hlogN_pos.le (by positivity)]
      rw [hl1]
      have hprod : (N : ℝ) ^ (1 - η) *
          (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1 + B * ((j : ℝ) + 1)) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ (1 - η) *
              (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1 + B * ((j : ℝ) + 1))
            ≤ (N : ℝ) ^ (1 - η) * (N : ℝ) ^ η := mul_le_mul_of_nonneg_left hLsm2 (by positivity)
          _ = (N : ℝ) := by
              rw [← Real.rpow_add hNpos, show 1 - η + η = 1 by ring, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_right hprod
        (Real.rpow_nonneg hlogN_pos.le (-(A + (p_t : ℝ))))
      have hsimp : (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1 + B * ((j : ℝ) + 1)) *
          (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) =
          (Real.log (N : ℝ)) ^ (1 + B * ((j : ℝ) + 1)) := by
        rw [← Real.rpow_add hlogN_pos]
        congr 1; ring
      rwa [mul_assoc, hsimp] at hmul
    calc C_b * (K : ℝ) * (Real.log (N : ℝ) / Real.log 2) *
          ∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j)
        ≤ C_b * (C_len * (N : ℝ) ^ (1 - η)) * (Real.log (N : ℝ) / Real.log 2) *
          (Real.log (N : ℝ)) ^ (B * ((j : ℝ) + 1)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le hCb) (by positivity))
            htau_sum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (C_b * C_len / Real.log 2) *
          ((N : ℝ) ^ (1 - η) * (Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (B * ((j : ℝ) + 1)))) := by
          ring
      _ ≤ (C_b * C_len / Real.log 2) *
          ((N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ)))) :=
          mul_le_mul_of_nonneg_left hpow_eat (by positivity)
      _ = (C_b * C_len / Real.log 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) := by ring
  calc ∑ r ∈ (Finset.Icc 1 Q).filter (fun r => r ≤ R₀), primPairSum (Finset.Ioc M₁ M₂) K b t j r
      ≤ ∑ r ∈ Finset.Icc 1 R₀, primPairSum (Finset.Ioc M₁ M₂) K b t j r := h1
    _ ≤ ∑ r ∈ Finset.Icc 1 R₀, C_b * (K : ℝ) *
          ((R₀ : ℝ) * ((r.divisors.card : ℝ) ^ j) *
            (ChenCore.primeAPError (M₂ : ℝ) r +
              if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
          ((r.divisors.card : ℝ) ^ j) * (Real.log (N : ℝ) / Real.log 2)) :=
        Finset.sum_le_sum hterm_small
    _ = C_b * (K : ℝ) * (R₀ : ℝ) *
          (∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j) *
            (ChenCore.primeAPError (M₂ : ℝ) r +
              if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r)) +
        C_b * (K : ℝ) * (Real.log (N : ℝ) / Real.log 2) *
          (∑ r ∈ Finset.Icc 1 R₀, ((r.divisors.card : ℝ) ^ j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (2 * C_b * C_len * CBV * η ^ (-A_small) + C_b * C_len / Real.log 2) *
          (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) := by
        linarith [hpartA, hpartB]

private lemma large_conductor_per_t
    {N M₁ M₂ M K t Q R₀ j p_t : ℕ} {b : ℕ → ℝ}
    {η σ' ε C_len C_b Cτ B A : ℝ}
    (hClen : 0 < C_len) (hCb : 0 ≤ C_b) (hCτ : 0 < Cτ) (hA : 0 < A)
    (hε_pos : 0 < ε) (hε_half : ε ≤ 1 / 2) (hε_η : ε ≤ η / 4) (hε_σ : ε ≤ (1 / 2 - σ') / 2)
    (hB_ge : 2 * (A + (p_t : ℝ) + 1) ≤ B)
    (hdiv_rpow : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ j) ≤ Cτ * (n : ℝ) ^ ε)
    (hN1 : (1 : ℝ) ≤ (N : ℝ)) (hlogN_ge2 : 2 ≤ Real.log (N : ℝ))
    (hQ1 : 1 ≤ Q) (hQleN : (Q : ℝ) ≤ (N : ℝ)) (hQleNσ' : (Q : ℝ) ≤ (N : ℝ) ^ σ')
    (hR0_ge_half : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (R₀ : ℝ))
    (hLmid : (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1) ≤ (N : ℝ) ^ (η / 4))
    (hLlast : (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1) ≤ (N : ℝ) ^ ((1 / 2 - σ') / 2))
    (hM₂ : M₂ ≤ M)
    (hM_le : (M : ℝ) ≤ C_len * (N : ℝ) ^ (1 - η))
    (hK_le : (K : ℝ) ≤ C_len * (N : ℝ) ^ (1 - η))
    (hMK_le : (M : ℝ) * (K : ℝ) ≤ C_len * (N : ℝ))
    (hb : ∀ n ∈ Finset.Icc 1 K, |b n| ≤ C_b) :
    ∑ r ∈ (Finset.Icc 1 Q).filter (fun r => ¬ r ≤ R₀), primPairSum (Finset.Ioc M₁ M₂) K b t j r ≤
      ((2 / Real.log 2) * (Cτ * (2 : ℝ) ^ ε * C_b) *
        (16 * C_len + 2 * Real.sqrt C_len)) *
        (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  let Sbig := (Finset.Icc 1 Q).filter (fun r => ¬ r ≤ R₀)
  let Kdyad : ℕ := Nat.log 2 Q + 1
  have hmaps_dyad : ∀ r ∈ Sbig, Nat.log 2 r ∈ Finset.range Kdyad := by
    intro r hr
    have hrQ : r ≤ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hrQ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_dyad]
  have hKdyad_le : (Kdyad : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 Q) ≤ (Q : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : Q ≠ 0)
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 Q)) (hpow.trans hQleN)
    rw [Real.log_pow] at hl
    have hdiv : (Nat.log 2 Q : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hl
    have h1_le : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [one_le_div hlog2_pos]
      have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    dsimp [Kdyad]
    push_cast
    have h2eq : Real.log (N : ℝ) / Real.log 2 + Real.log (N : ℝ) / Real.log 2 =
        (2 / Real.log 2) * Real.log (N : ℝ) := by ring
    linarith
  have hpow_mid : (N : ℝ) ^ ε * (N : ℝ) ^ (1 - η / 2) ≤
      (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by
    have h1 : (N : ℝ) ^ (ε + (1 - η / 2)) * (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (ε + (1 - η / 2)) * (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1)
          ≤ (N : ℝ) ^ (ε + (1 - η / 2)) * (N : ℝ) ^ (η / 4) :=
            mul_le_mul_of_nonneg_left hLmid (by positivity)
        _ = (N : ℝ) ^ (ε + (1 - η / 2) + η / 4) := (Real.rpow_add hNpos _ _).symm
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    rw [← Real.rpow_add hNpos, Real.rpow_neg hlogN_pos.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos _)]
    exact h1
  have hpow_last : (N : ℝ) ^ ε * (N : ℝ) ^ σ' * (N : ℝ) ^ (1 / 2 : ℝ) ≤
      (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by
    have h1 : (N : ℝ) ^ (ε + σ' + 1 / 2) * (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (ε + σ' + 1 / 2) * (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1)
          ≤ (N : ℝ) ^ (ε + σ' + 1 / 2) * (N : ℝ) ^ ((1 / 2 - σ') / 2) :=
            mul_le_mul_of_nonneg_left hLlast (by positivity)
        _ = (N : ℝ) ^ (ε + σ' + 1 / 2 + (1 / 2 - σ') / 2) := (Real.rpow_add hNpos _ _).symm
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, Real.rpow_neg hlogN_pos.le,
      ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos _)]
    exact h1
  have hMsqrtK : (M : ℝ) * Real.sqrt (K : ℝ) ≤ C_len * (N : ℝ) ^ (1 - η / 2) := by
    have h1 : (M : ℝ) * Real.sqrt (K : ℝ) = Real.sqrt ((M : ℝ) * (K : ℝ)) * Real.sqrt (M : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg M)]
      have hsqM := Real.mul_self_sqrt (Nat.cast_nonneg M)
      calc (M : ℝ) * Real.sqrt (K : ℝ)
          = (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * Real.sqrt (K : ℝ) := by rw [hsqM]
        _ = Real.sqrt (M : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt (M : ℝ) := by ring
    rw [h1]
    calc Real.sqrt ((M : ℝ) * (K : ℝ)) * Real.sqrt (M : ℝ)
        ≤ Real.sqrt (C_len * (N : ℝ)) * Real.sqrt (C_len * (N : ℝ) ^ (1 - η)) :=
          mul_le_mul (Real.sqrt_le_sqrt hMK_le) (Real.sqrt_le_sqrt hM_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt C_len * Real.sqrt C_len) *
          (Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) ^ (1 - η))) := by
          rw [Real.sqrt_mul hClen.le, Real.sqrt_mul hClen.le]; ring
      _ = C_len * (N : ℝ) ^ (1 - η / 2) := by
          rw [Real.mul_self_sqrt hClen.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
          congr 2; ring
  have hKsqrtM : Real.sqrt (M : ℝ) * (K : ℝ) ≤ C_len * (N : ℝ) ^ (1 - η / 2) := by
    have h1 : Real.sqrt (M : ℝ) * (K : ℝ) = Real.sqrt ((M : ℝ) * (K : ℝ)) * Real.sqrt (K : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg M)]
      have hsqK := Real.mul_self_sqrt (Nat.cast_nonneg K)
      calc Real.sqrt (M : ℝ) * (K : ℝ)
          = Real.sqrt (M : ℝ) * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) := by rw [hsqK]
        _ = Real.sqrt (M : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) := by ring
    rw [h1]
    calc Real.sqrt ((M : ℝ) * (K : ℝ)) * Real.sqrt (K : ℝ)
        ≤ Real.sqrt (C_len * (N : ℝ)) * Real.sqrt (C_len * (N : ℝ) ^ (1 - η)) :=
          mul_le_mul (Real.sqrt_le_sqrt hMK_le) (Real.sqrt_le_sqrt hK_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt C_len * Real.sqrt C_len) *
          (Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) ^ (1 - η))) := by
          rw [Real.sqrt_mul hClen.le, Real.sqrt_mul hClen.le]; ring
      _ = C_len * (N : ℝ) ^ (1 - η / 2) := by
          rw [Real.mul_self_sqrt hClen.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
          congr 2; ring
  have hsqrtMK : Real.sqrt ((M : ℝ) * (K : ℝ)) ≤ Real.sqrt C_len * (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc Real.sqrt ((M : ℝ) * (K : ℝ))
        ≤ Real.sqrt (C_len * (N : ℝ)) := Real.sqrt_le_sqrt hMK_le
      _ = Real.sqrt C_len * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul hClen.le, Real.sqrt_eq_rpow (N : ℝ)]
  have hblk_le : ∀ k ∈ Finset.range Kdyad,
      ∑ r ∈ Sbig.filter (fun r => Nat.log 2 r = k), primPairSum (Finset.Ioc M₁ M₂) K b t j r ≤
      (Cτ * (2 : ℝ) ^ ε * C_b) * (16 * C_len + 2 * Real.sqrt C_len) *
        (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by
    intro k _
    let blk := Sbig.filter (fun r => Nat.log 2 r = k)
    change ∑ r ∈ blk, primPairSum (Finset.Ioc M₁ M₂) K b t j r ≤ _
    by_cases hemp : blk = ∅
    · rw [hemp, Finset.sum_empty]
      positivity
    · obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hr₀_S : r₀ ∈ Sbig := (Finset.mem_filter.mp hr₀).1
      have hr₀_log : Nat.log 2 r₀ = k := (Finset.mem_filter.mp hr₀).2
      have hr₀_gt : R₀ < r₀ := Nat.lt_of_not_ge (Finset.mem_filter.mp hr₀_S).2
      have hr₀_Q : r₀ ≤ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₀_S).1).2
      let R : ℕ := 2 ^ k
      have hR_pos : (0 : ℝ) < (R : ℝ) := by dsimp [R]; positivity
      have hR_le_Q : (R : ℝ) ≤ (Q : ℝ) := by
        have h1 : R ≤ r₀ := by
          dsimp [R]; rw [← hr₀_log]; exact Nat.pow_log_le_self 2 (by omega)
        exact_mod_cast h1.trans hr₀_Q
      have hR0_le_2R : (R₀ : ℝ) ≤ 2 * (R : ℝ) := by
        have h1 : r₀ < 2 * R := by
          dsimp [R]; rw [← hr₀_log, mul_comm, ← pow_succ]
          exact Nat.lt_pow_succ_log_self (by decide) r₀
        have h2 : R₀ ≤ 2 * R := by omega
        exact_mod_cast h2
      let Rtop : ℕ := min Q (2 * R)
      have hRtop_le_Q : (Rtop : ℝ) ≤ (Q : ℝ) := by exact_mod_cast min_le_left Q (2 * R)
      have hRtop_le_2R : (Rtop : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast min_le_right Q (2 * R)
      have hsub_blk : blk ⊆ Finset.Icc 1 Rtop := by
        intro r hr
        have hrS := (Finset.mem_filter.mp hr).1
        have hrlog := (Finset.mem_filter.mp hr).2
        have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1
        have hr2R : r ≤ 2 * R := by
          have hlt : r < 2 * R := by
            dsimp [R]; rw [← hrlog, mul_comm, ← pow_succ]
            exact Nat.lt_pow_succ_log_self (by decide) r
          omega
        exact Finset.mem_Icc.mpr ⟨hrI.1, le_min hrI.2 hr2R⟩
      have hpull :
          ∑ r ∈ blk, primPairSum (Finset.Ioc M₁ M₂) K b t j r ≤
          Cτ * (2 : ℝ) ^ ε * (R : ℝ) ^ (ε - 1) *
          ∑ r ∈ Finset.Icc 1 Rtop,
            ((r : ℝ) / (r.totient : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
              ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖ := by
        have hterm : ∀ r ∈ blk,
            primPairSum (Finset.Ioc M₁ M₂) K b t j r ≤
              Cτ * (2 : ℝ) ^ ε * (R : ℝ) ^ (ε - 1) *
                (((r : ℝ) / (r.totient : ℝ)) *
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                      (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
                    ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖) := by
          intro r hr
          have hrS := (Finset.mem_filter.mp hr).1
          have hrlog := (Finset.mem_filter.mp hr).2
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).1
          have hr_ge_R : (R : ℝ) ≤ (r : ℝ) := by
            have : R ≤ r := by
              dsimp [R]; rw [← hrlog]; exact Nat.pow_log_le_self 2 (by omega)
            exact_mod_cast this
          have hr_le_2R : (r : ℝ) ≤ 2 * (R : ℝ) := by
            have hlt : r < 2 * R := by
              dsimp [R]; rw [← hrlog, mul_comm, ← pow_succ]
              exact Nat.lt_pow_succ_log_self (by decide) r
            exact_mod_cast hlt.le
          have htau_r : ((r.divisors.card : ℝ) ^ j) ≤ Cτ * (2 : ℝ) ^ ε * (R : ℝ) ^ ε := by
            calc ((r.divisors.card : ℝ) ^ j)
                ≤ Cτ * (r : ℝ) ^ ε := hdiv_rpow r hr1
              _ ≤ Cτ * (2 * (R : ℝ)) ^ ε :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (by positivity) hr_le_2R hε_pos.le) hCτ.le
              _ = Cτ * (2 : ℝ) ^ ε * (R : ℝ) ^ ε := by
                  rw [Real.mul_rpow (by norm_num) hR_pos.le]; ring
          have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
          have hinv_r : (1 : ℝ) / (r : ℝ) ≤ (1 : ℝ) / (R : ℝ) :=
            one_div_le_one_div_of_le hR_pos hr_ge_R
          have hcoeff : ((r.divisors.card : ℝ) ^ j) / (r.totient : ℝ) ≤
              Cτ * (2 : ℝ) ^ ε * (R : ℝ) ^ (ε - 1) * ((r : ℝ) / (r.totient : ℝ)) := by
            have hrew : ((r.divisors.card : ℝ) ^ j) / (r.totient : ℝ) =
                (((r.divisors.card : ℝ) ^ j) * (1 / (r : ℝ))) * ((r : ℝ) / (r.totient : ℝ)) := by
              field_simp [hr_pos.ne']
            rw [hrew]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hrexp : (R : ℝ) ^ ε * (1 / (R : ℝ)) = (R : ℝ) ^ (ε - 1) := by
              rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hR_pos, sub_eq_add_neg]
            calc ((r.divisors.card : ℝ) ^ j) * (1 / (r : ℝ))
                ≤ (Cτ * (2 : ℝ) ^ ε * (R : ℝ) ^ ε) * (1 / (R : ℝ)) :=
                  mul_le_mul htau_r hinv_r (by positivity) (by positivity)
              _ = Cτ * (2 : ℝ) ^ ε * ((R : ℝ) ^ ε * (1 / (R : ℝ))) := by ring
              _ = Cτ * (2 : ℝ) ^ ε * (R : ℝ) ^ (ε - 1) := by rw [hrexp]
          unfold primPairSum
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hcoeff
            (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        calc ∑ r ∈ blk, primPairSum (Finset.Ioc M₁ M₂) K b t j r
            ≤ ∑ r ∈ blk, Cτ * (2 : ℝ) ^ ε * (R : ℝ) ^ (ε - 1) *
                (((r : ℝ) / (r.totient : ℝ)) *
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                      (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
                    ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖) :=
              Finset.sum_le_sum hterm
          _ = Cτ * (2 : ℝ) ^ ε * (R : ℝ) ^ (ε - 1) *
              ∑ r ∈ blk, (((r : ℝ) / (r.totient : ℝ)) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                    (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
                  ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ Cτ * (2 : ℝ) ^ ε * (R : ℝ) ^ (ε - 1) *
              ∑ r ∈ Finset.Icc 1 Rtop, (((r : ℝ) / (r.totient : ℝ)) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                    (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
                  ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_blk
                  (fun _ _ _ => mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))
                (by positivity)
      have hbilin := large_sieve_bilinear_bound M₁ M₂ M K t Rtop b hM₂ hCb hb
      have hRtop_Rε : (R : ℝ) ^ (ε - 1) * (Rtop : ℝ) ≤ 2 * (N : ℝ) ^ ε := by
        have h1 : (R : ℝ) ^ (ε - 1) * (R : ℝ) = (R : ℝ) ^ ε := by
          rw [← Real.rpow_add_one hR_pos.ne', sub_add_cancel]
        have hR_le_N : (R : ℝ) ≤ (N : ℝ) := hR_le_Q.trans hQleN
        calc (R : ℝ) ^ (ε - 1) * (Rtop : ℝ)
            ≤ (R : ℝ) ^ (ε - 1) * (2 * (R : ℝ)) :=
              mul_le_mul_of_nonneg_left hRtop_le_2R (by positivity)
          _ = 2 * ((R : ℝ) ^ (ε - 1) * (R : ℝ)) := by ring
          _ = 2 * (R : ℝ) ^ ε := by rw [h1]
          _ ≤ 2 * (N : ℝ) ^ ε :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR_pos.le hR_le_N hε_pos.le) (by norm_num)
      have hT1 : (R : ℝ) ^ (ε - 1) * (4 * (M : ℝ) * (K : ℝ)) ≤
          8 * C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by
        have hR_ge_L : (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (R : ℝ) := by linarith
        have hR_rpow : (R : ℝ) ^ (ε - 1) ≤ 2 * (Real.log (N : ℝ)) ^ (-(B / 2)) := by
          have hR1 : (1 : ℝ) ≤ (R : ℝ) := by dsimp [R]; exact_mod_cast Nat.one_le_two_pow
          have h1 : (R : ℝ) ^ (ε - 1) ≤ (R : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
          have h2 : (R : ℝ) ^ (-(1 / 2 : ℝ)) ≤
              ((1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ B) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg hR_pos.le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hR_ge_L (by norm_num))
          have h3 : ((1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ B) ^ (-(1 / 2 : ℝ)) =
              2 * (Real.log (N : ℝ)) ^ (-(B / 2)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hlogN_pos.le]
            have h4 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
                ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h4]
            congr 2; ring
          exact (h1.trans h2).trans h3.le
        have hlog_dec : (Real.log (N : ℝ)) ^ (-(B / 2)) ≤
            (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        calc (R : ℝ) ^ (ε - 1) * (4 * (M : ℝ) * (K : ℝ))
            ≤ (2 * (Real.log (N : ℝ)) ^ (-(B / 2))) * (4 * (C_len * (N : ℝ))) :=
              mul_le_mul hR_rpow (by linarith) (by positivity) (by positivity)
          _ ≤ (2 * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1))) * (4 * (C_len * (N : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_dec (by norm_num)) (by positivity)
          _ = 8 * C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by ring
      have hT2 : (R : ℝ) ^ (ε - 1) * (2 * (Rtop : ℝ) * (M : ℝ) * Real.sqrt (K : ℝ)) ≤
          4 * C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by
        calc (R : ℝ) ^ (ε - 1) * (2 * (Rtop : ℝ) * (M : ℝ) * Real.sqrt (K : ℝ))
            = 2 * ((R : ℝ) ^ (ε - 1) * (Rtop : ℝ)) * ((M : ℝ) * Real.sqrt (K : ℝ)) := by ring
          _ ≤ 2 * (2 * (N : ℝ) ^ ε) * (C_len * (N : ℝ) ^ (1 - η / 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hRtop_Rε (by norm_num)) hMsqrtK
                (by positivity) (by positivity)
          _ = 4 * C_len * ((N : ℝ) ^ ε * (N : ℝ) ^ (1 - η / 2)) := by ring
          _ ≤ 4 * C_len * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hpow_mid (by positivity)
          _ = 4 * C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by ring
      have hT3 : (R : ℝ) ^ (ε - 1) * (2 * (Rtop : ℝ) * Real.sqrt (M : ℝ) * (K : ℝ)) ≤
          4 * C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by
        calc (R : ℝ) ^ (ε - 1) * (2 * (Rtop : ℝ) * Real.sqrt (M : ℝ) * (K : ℝ))
            = 2 * ((R : ℝ) ^ (ε - 1) * (Rtop : ℝ)) * (Real.sqrt (M : ℝ) * (K : ℝ)) := by ring
          _ ≤ 2 * (2 * (N : ℝ) ^ ε) * (C_len * (N : ℝ) ^ (1 - η / 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hRtop_Rε (by norm_num)) hKsqrtM
                (by positivity) (by positivity)
          _ = 4 * C_len * ((N : ℝ) ^ ε * (N : ℝ) ^ (1 - η / 2)) := by ring
          _ ≤ 4 * C_len * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hpow_mid (by positivity)
          _ = 4 * C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by ring
      have hT4 : (R : ℝ) ^ (ε - 1) * ((Rtop : ℝ) ^ 2 * Real.sqrt ((M : ℝ) * (K : ℝ))) ≤
          2 * Real.sqrt C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by
        have hRtop_N : (Rtop : ℝ) ≤ (N : ℝ) ^ σ' := hRtop_le_Q.trans hQleNσ'
        calc (R : ℝ) ^ (ε - 1) * ((Rtop : ℝ) ^ 2 * Real.sqrt ((M : ℝ) * (K : ℝ)))
            = ((R : ℝ) ^ (ε - 1) * (Rtop : ℝ)) * (Rtop : ℝ) * Real.sqrt ((M : ℝ) * (K : ℝ)) := by ring
          _ ≤ (2 * (N : ℝ) ^ ε) * (N : ℝ) ^ σ' * (Real.sqrt C_len * (N : ℝ) ^ (1 / 2 : ℝ)) :=
              mul_le_mul (mul_le_mul hRtop_Rε hRtop_N (Nat.cast_nonneg _) (by positivity))
                hsqrtMK (Real.sqrt_nonneg _) (by positivity)
          _ = 2 * Real.sqrt C_len * ((N : ℝ) ^ ε * (N : ℝ) ^ σ' * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ ≤ 2 * Real.sqrt C_len * ((N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hpow_last (by positivity)
          _ = 2 * Real.sqrt C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by ring
      calc ∑ r ∈ blk, primPairSum (Finset.Ioc M₁ M₂) K b t j r
          ≤ Cτ * (2 : ℝ) ^ ε * (R : ℝ) ^ (ε - 1) *
            (C_b * (4 * (M : ℝ) * (K : ℝ) +
              2 * (Rtop : ℝ) * (M : ℝ) * Real.sqrt (K : ℝ) +
              2 * (Rtop : ℝ) * Real.sqrt (M : ℝ) * (K : ℝ) +
              (Rtop : ℝ) ^ 2 * Real.sqrt ((M : ℝ) * (K : ℝ)))) :=
            hpull.trans (mul_le_mul_of_nonneg_left hbilin (by positivity))
        _ = (Cτ * (2 : ℝ) ^ ε * C_b) *
            ((R : ℝ) ^ (ε - 1) * (4 * (M : ℝ) * (K : ℝ)) +
             (R : ℝ) ^ (ε - 1) * (2 * (Rtop : ℝ) * (M : ℝ) * Real.sqrt (K : ℝ)) +
             (R : ℝ) ^ (ε - 1) * (2 * (Rtop : ℝ) * Real.sqrt (M : ℝ) * (K : ℝ)) +
             (R : ℝ) ^ (ε - 1) * ((Rtop : ℝ) ^ 2 * Real.sqrt ((M : ℝ) * (K : ℝ)))) := by ring
        _ ≤ (Cτ * (2 : ℝ) ^ ε * C_b) *
            (8 * C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) +
             4 * C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) +
             4 * C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) +
             2 * Real.sqrt C_len * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [hT1, hT2, hT3, hT4]
        _ = (Cτ * (2 : ℝ) ^ ε * C_b) * (16 * C_len + 2 * Real.sqrt C_len) *
            (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) := by ring
  calc ∑ k ∈ Finset.range Kdyad,
        ∑ r ∈ Sbig.filter (fun r => Nat.log 2 r = k), primPairSum (Finset.Ioc M₁ M₂) K b t j r
      ≤ ∑ _k ∈ Finset.range Kdyad,
          (Cτ * (2 : ℝ) ^ ε * C_b) * (16 * C_len + 2 * Real.sqrt C_len) *
            (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1)) :=
        Finset.sum_le_sum hblk_le
    _ = (Kdyad : ℝ) *
          ((Cτ * (2 : ℝ) ^ ε * C_b) * (16 * C_len + 2 * Real.sqrt C_len) *
            (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 / Real.log 2) * Real.log (N : ℝ)) *
          ((Cτ * (2 : ℝ) ^ ε * C_b) * (16 * C_len + 2 * Real.sqrt C_len) *
            (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hKdyad_le (by positivity)
    _ = ((2 / Real.log 2) * (Cτ * (2 : ℝ) ^ ε * C_b) * (16 * C_len + 2 * Real.sqrt C_len)) *
          (N : ℝ) * (Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ) + 1))) := by ring
    _ = ((2 / Real.log 2) * (Cτ * (2 : ℝ) ^ ε * C_b) * (16 * C_len + 2 * Real.sqrt C_len)) *
          (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) := by
        congr 1
        have hne : (1 : ℝ) + -(A + (p_t : ℝ) + 1) ≠ 0 := by
          have : (0 : ℝ) ≤ (p_t : ℝ) := by positivity
          linarith
        rw [← Real.rpow_one_add' hlogN_pos.le hne]
        congr 1; ring

/-! ### 2. Main rectangular convolution Bombieri-Vinogradov theorem -/

/-- Uniform divisor-weighted Bombieri-Vinogradov estimate for rectangular convolutions
of primes in `Ioc M₁ M₂` with a bounded sequence `b` on `[1, K]`, valid for any fixed
`η > 0`, `σ < 1 / 2`, `C_len > 0`, `C_b ≥ 0`, `j : ℕ`, `A > 0`. -/
theorem rectangular_conv_bv
    (η σ C_len C_b : ℝ) (hη : 0 < η) (hσ : σ < 1 / 2) (hClen : 0 < C_len) (hCb : 0 ≤ C_b)
    (j : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (M₁ M₂ M K : ℕ) (b : ℕ → ℝ),
        M₂ ≤ M →
        (M₁ = 0 ∨ (N : ℝ) ^ η ≤ (M₁ : ℝ)) →
        (N : ℝ) ^ η ≤ (M₂ : ℝ) →
        (M : ℝ) ≤ C_len * (N : ℝ) ^ (1 - η) →
        (N : ℝ) ^ η ≤ (K : ℝ) →
        (K : ℝ) ≤ C_len * (N : ℝ) ^ (1 - η) →
        (M : ℝ) * (K : ℝ) ≤ C_len * (N : ℝ) →
        (∀ n ∈ Finset.Icc 1 K, |b n| ≤ C_b) →
        ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
          ((q.divisors.card : ℝ) ^ j) * convAPError (Finset.Ioc M₁ M₂) K b q ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  let σ' : ℝ := max σ (1 / 4)
  have hσ'0 : 0 < σ' := lt_of_lt_of_le (by norm_num) (le_max_right σ (1 / 4))
  have hσ'_lt : σ' < 1 / 2 := max_lt hσ (by norm_num)
  have hσ_le : σ ≤ σ' := le_max_left σ (1 / 4)
  let ε : ℝ := min (1 / 2) (min (η / 4) ((1 / 2 - σ') / 2))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_η : ε ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_σ : ε ≤ (1 / 2 - σ') / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Cτ, hCτ, hdiv_rpow⟩ := ExceptionalModuli.divisors_card_pow_le_rpow j hε_pos
  let p_t : ℕ := 2 ^ j + 1
  let B : ℝ := 2 * (A + (p_t : ℝ) + 2)
  have hp_t_nn : (0 : ℝ) ≤ (p_t : ℝ) := by positivity
  have hB_ge2 : 2 ≤ B := by dsimp [B]; linarith
  let A_small : ℝ := A + B + (p_t : ℝ) + 1
  have hAsmall_pos : 0 < A_small := by dsimp [A_small, B]; linarith
  obtain ⟨CBV, hCBV, hBV_ev⟩ := PrimeBV.max_prime_bv_weighted (1 / 4 : ℝ) (by norm_num) j A_small hAsmall_pos
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hBV_ev
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_t : ℝ := 2 * (2 : ℝ) ^ p_t
  let D_inner : ℝ :=
    (2 * C_b * C_len * CBV * η ^ (-A_small) + C_b * C_len / Real.log 2) +
    ((2 / Real.log 2) * (Cτ * (2 : ℝ) ^ ε * C_b) * (16 * C_len + 2 * Real.sqrt C_len))
  let C : ℝ := C_t * D_inner + 1
  refine ⟨C, by dsimp [C, C_t, D_inner]; positivity, ?_⟩
  have hN_cast : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hN_rpow_η : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη).comp hN_cast
  have hL_R0 : ∀ᶠ N : ℕ in Filter.atTop, (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) ^ (η / 4) :=
    hN_cast.eventually (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow B (by positivity))
  have hL_small2 : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1 + B * ((j : ℝ) + 1)) ≤ (N : ℝ) ^ η :=
    hN_cast.eventually (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow _ hη)
  have hL_mid : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1) ≤ (N : ℝ) ^ (η / 4) :=
    hN_cast.eventually (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow _ (by linarith))
  have hL_last : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (N : ℝ)) ^ (A + (p_t : ℝ) + 1) ≤ (N : ℝ) ^ ((1 / 2 - σ') / 2) :=
    hN_cast.eventually (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow _ (by linarith))
  filter_upwards [hN_cast.eventually_ge_atTop (Real.exp 2),
    hN_rpow_η.eventually_ge_atTop (max X₀ 2),
    hL_R0, hL_small2, hL_mid, hL_last]
    with N hNe hNη hLR0 hLsm2 hLmid hLlast
  intro M₁ M₂ M K b hM₂ hM₁_or hM₂_ge hM_le _hK_ge hK_le hMK_le hb
  have hN1 : (1 : ℝ) ≤ (N : ℝ) :=
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (1 : ℝ) ≤ Real.exp 2).trans hNe
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 2) hNe
    rwa [Real.log_exp] at h
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  by_cases hM12 : M₁ ≤ M₂
  swap
  · have hempty : Finset.Ioc M₁ M₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : ∀ q, convAPError (Finset.Ioc M₁ M₂) K b q = 0 := by
      intro q
      rw [hempty]
      unfold convAPError
      split_ifs with hq
      · rfl
      · apply le_antisymm _
          ((abs_nonneg _).trans (Finset.le_sup' (f := fun c =>
            |(∑ m ∈ (∅ : Finset ℕ).filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
                if Nat.mod (m * n) q = c then b n else 0)
             - (1 / (q.totient : ℝ)) *
               (∑ m ∈ (∅ : Finset ℕ).filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
                if Nat.Coprime (m * n) q then b n else 0)|)
            (coprime_mod_one_mem_filter hq)))
        apply Finset.sup'_le
        intro c _
        simp
    simp_rw [hzero, mul_zero, Finset.sum_const_zero]
    have hC_nn : 0 ≤ C := by dsimp [C, C_t, D_inner]; positivity
    positivity
  let Q : ℕ := ⌊(N : ℝ) ^ σ'⌋₊
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hN1 hσ'0.le)
  have hQleN : (Q : ℝ) ≤ (N : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hN1 (by linarith))
  have hQleNσ' : (Q : ℝ) ≤ (N : ℝ) ^ σ' := Nat.floor_le (by positivity)
  have hsubQ : Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊ ⊆ Finset.Icc 1 Q :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1 hσ_le))
  have hmono_Q :
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
        ((q.divisors.card : ℝ) ^ j) * convAPError (Finset.Ioc M₁ M₂) K b q ≤
      ∑ q ∈ Finset.Icc 1 Q,
        ((q.divisors.card : ℝ) ^ j) * convAPError (Finset.Ioc M₁ M₂) K b q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubQ
      (fun q _ _ => mul_nonneg (by positivity) (convAPError_nonneg _ _ _ _))
  let R₀ : ℕ := ⌊(Real.log (N : ℝ)) ^ B⌋₊
  have hlogB_ge2 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ B := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hlogN_ge2 zero_le_one
      _ ≤ (Real.log (N : ℝ)) ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hR0_le : (R₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ B := Nat.floor_le (by positivity)
  have hR0_ge_half : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (R₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ B)
    change (Real.log (N : ℝ)) ^ B < (R₀ : ℝ) + 1 at hlt
    linarith
  have htsum : ∑ t ∈ Finset.Icc 1 Q, (((t.divisors.card : ℝ) ^ j) / (t.totient : ℝ)) ≤
      C_t * (Real.log (N : ℝ)) ^ (p_t : ℝ) := by
    have h1 := ExceptionalModuli.sum_divisors_pow_div_totient_le j Q hQ1
    have hlogQ : 1 + Real.log (Q : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hl := Real.log_le_log (by exact_mod_cast hQ1) hQleN
      linarith
    have hlogQ_nn : 0 ≤ 1 + Real.log (Q : ℝ) := by
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      linarith [Real.log_nonneg this]
    calc ∑ t ∈ Finset.Icc 1 Q, (((t.divisors.card : ℝ) ^ j) / (t.totient : ℝ))
        ≤ 2 * (1 + Real.log (Q : ℝ)) ^ p_t := h1
      _ ≤ 2 * (2 * Real.log (N : ℝ)) ^ p_t :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogQ_nn hlogQ p_t) (by norm_num)
      _ = C_t * (Real.log (N : ℝ)) ^ (p_t : ℝ) := by
          dsimp [C_t]
          rw [mul_pow, ← Real.rpow_natCast (Real.log (N : ℝ)) p_t]
          ring
  have hper_t : ∀ t ∈ Finset.Icc 1 Q,
      ∑ r ∈ Finset.Icc 1 Q, primPairSum (Finset.Ioc M₁ M₂) K b t j r ≤
        D_inner * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ))) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htN : (t : ℝ) ≤ (N : ℝ) :=
      (by exact_mod_cast (Finset.mem_Icc.mp ht).2 : (t : ℝ) ≤ (Q : ℝ)).trans hQleN
    have hsplit_r : ∑ r ∈ Finset.Icc 1 Q, primPairSum (Finset.Ioc M₁ M₂) K b t j r =
        (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => r ≤ R₀),
          primPairSum (Finset.Ioc M₁ M₂) K b t j r) +
        (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => ¬ r ≤ R₀),
          primPairSum (Finset.Ioc M₁ M₂) K b t j r) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Q) (fun r => r ≤ R₀) _).symm
    have hsmall := small_conductor_per_t (Q := Q) (p_t := p_t) (B := B)
      hη hClen hCb hCBV (by linarith : 0 < B) hAsmall_pos (by dsimp [A_small]; linarith)
      hNpos hlogN_ge2 hNη hLR0 hLsm2 hX₀ ht1 htN hR0_le
      hM12 hM₂ hM₁_or hM₂_ge hK_le hMK_le hb
    have hlarge := large_conductor_per_t (M₁ := M₁) (t := t) (Q := Q) (R₀ := R₀) (p_t := p_t) (B := B)
      hClen hCb hCτ hA hε_pos hε_half hε_η hε_σ (by dsimp [B]; linarith)
      hdiv_rpow hN1 hlogN_ge2 hQ1 hQleN hQleNσ' hR0_ge_half hLmid hLlast
      hM₂ hM_le hK_le hMK_le hb
    dsimp [D_inner]
    linarith [hsplit_r, hsmall, hlarge]
  have hD_nn : 0 ≤ D_inner := by dsimp [D_inner]; positivity
  have hCD : C_t * D_inner ≤ C := by dsimp [C]; linarith
  have hfinal_Q :
      ∑ q ∈ Finset.Icc 1 Q,
        ((q.divisors.card : ℝ) ^ j) * convAPError (Finset.Ioc M₁ M₂) K b q ≤
      C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
    calc ∑ q ∈ Finset.Icc 1 Q,
            ((q.divisors.card : ℝ) ^ j) * convAPError (Finset.Ioc M₁ M₂) K b q
        ≤ ∑ t ∈ Finset.Icc 1 Q,
            (((t.divisors.card : ℝ) ^ j) / (t.totient : ℝ)) *
            ∑ r ∈ Finset.Icc 1 Q, primPairSum (Finset.Ioc M₁ M₂) K b t j r :=
          convAPError_sum_le_primitive (Finset.Ioc M₁ M₂) K b j Q
      _ ≤ ∑ t ∈ Finset.Icc 1 Q,
            (((t.divisors.card : ℝ) ^ j) / (t.totient : ℝ)) *
              (D_inner * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ)))) :=
          Finset.sum_le_sum fun t ht =>
            mul_le_mul_of_nonneg_left (hper_t t ht) (by positivity)
      _ = (∑ t ∈ Finset.Icc 1 Q, (((t.divisors.card : ℝ) ^ j) / (t.totient : ℝ))) *
            (D_inner * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ)))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (C_t * (Real.log (N : ℝ)) ^ (p_t : ℝ)) *
            (D_inner * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ)))) :=
          mul_le_mul_of_nonneg_right htsum (by positivity)
      _ = (C_t * D_inner) * (N : ℝ) *
            ((Real.log (N : ℝ)) ^ (p_t : ℝ) * (Real.log (N : ℝ)) ^ (-(A + (p_t : ℝ)))) := by ring
      _ = (C_t * D_inner) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
          rw [← Real.rpow_add hlogN_pos]
          congr 2; ring
      _ ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCD hNpos.le) (by positivity)
  exact hmono_Q.trans hfinal_Q

end ConvBV
