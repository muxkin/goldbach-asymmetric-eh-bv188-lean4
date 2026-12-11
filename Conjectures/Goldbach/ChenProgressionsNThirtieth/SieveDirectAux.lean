import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens

open scoped BigOperators
open Finset Filter MeasureTheory BuchstabSwitching ChenCore BjsBridge ChenMertens

namespace SieveDirect

/-! ### 1. Direct Remainder Error, Elementary Analytic Helpers, and `li2` Asymptotic -/

/-- Modulus-only direct sieve remainder error (independent of residue class `a`). -/
noncomputable def directRemError (N d : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
    ((k.divisors.card : ℝ) ^ 3) * maxPrimeAPError (N : ℝ) (d * k)

theorem directRemError_nonneg (N d : ℕ) : 0 ≤ directRemError N d :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (PrimeBV.maxPrimeAPError_nonneg _ _)

/-- Small odd primes below `u₀` used for the BJS pre-sieve block `Q`. -/
noncomputable def smallPrimeSet (u₀ : ℝ) : Finset ℕ :=
  (range (Nat.ceil u₀)).filter (fun p => p.Prime ∧ 2 < p)

/-- Product `C_Q` of all odd primes below `u₀`. -/
noncomputable def prodSmallPrimes (u₀ : ℝ) : ℝ :=
  ∏ p ∈ smallPrimeSet u₀, (p : ℝ)

lemma prodSmallPrimes_ge_one (u₀ : ℝ) : 1 ≤ prodSmallPrimes u₀ := by
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) → (1 : ℝ) ≤ ∏ p ∈ s, (p : ℝ) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert p s hp ih =>
      intro h
      rw [prod_insert hp]
      have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h p (mem_insert_self p s)
      have h2 := ih fun q hq => h q (mem_insert_of_mem hq)
      nlinarith
  exact haux (smallPrimeSet u₀) fun p hp => by have := (mem_filter.mp hp).2.2; omega

lemma prodSmallPrimes_pos (u₀ : ℝ) : 0 < prodSmallPrimes u₀ :=
  lt_of_lt_of_le zero_lt_one (prodSmallPrimes_ge_one u₀)

lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx α] at h1
  rw [le_div_iff₀ hα]
  linarith

lemma exists_nat_log_pow_le_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (k : ℕ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (Real.log (N : ℝ)) ^ k ≤ c * (N : ℝ) ^ α := by
  set β : ℝ := α / (2 * ((k : ℝ) + 1))
  have hβ : 0 < β := by dsimp [β]; positivity
  set B : ℝ := (1 / β) ^ k / c
  have hB : 0 < B := by dsimp [B]; positivity
  set N₀ : ℕ := max 4 (Nat.ceil ((max B 1) ^ ((α / 2)⁻¹)))
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h1 : Real.log (N : ℝ) ≤ (1 / β) * (N : ℝ) ^ β := by
    simpa [div_eq_mul_inv, mul_comm] using log_le_rpow_div hNpos hβ
  have hkβ : β * (k : ℝ) ≤ α / 2 := by
    dsimp [β]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h2 : (Real.log (N : ℝ)) ^ k ≤ (1 / β) ^ k * (N : ℝ) ^ (α / 2) :=
    calc (Real.log (N : ℝ)) ^ k
        ≤ ((1 / β) * (N : ℝ) ^ β) ^ k := pow_le_pow_left₀ (Real.log_nonneg hN1) h1 k
      _ = (1 / β) ^ k * ((N : ℝ) ^ β) ^ k := mul_pow _ _ _
      _ = (1 / β) ^ k * (N : ℝ) ^ (β * (k : ℝ)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ β) k, ← Real.rpow_mul hNpos.le]
      _ ≤ (1 / β) ^ k * (N : ℝ) ^ (α / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hkβ) (by positivity)
  have hbase : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hNge : (max B 1) ^ ((α / 2)⁻¹) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hNα2 : B ≤ (N : ℝ) ^ (α / 2) := (le_max_left B 1).trans <|
    calc max B 1 = ((max B 1) ^ ((α / 2)⁻¹)) ^ (α / 2) := by
          rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ (by positivity), Real.rpow_one]
      _ ≤ (N : ℝ) ^ (α / 2) := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hNge (by positivity)
  have h3 : (1 / β) ^ k ≤ c * (N : ℝ) ^ (α / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hNα2 hc.le
    have hBeq : c * B = (1 / β) ^ k := by dsimp [B]; field_simp [hc.ne']
    linarith
  calc (Real.log (N : ℝ)) ^ k
      ≤ (1 / β) ^ k * (N : ℝ) ^ (α / 2) := h2
    _ ≤ (c * (N : ℝ) ^ (α / 2)) * (N : ℝ) ^ (α / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = c * (N : ℝ) ^ α := by rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring

lemma primeFactors_card_le_log2 {N : ℕ} (hN : 2 ≤ N) :
    N.primeFactors.card ≤ Nat.log 2 N := by
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, 2 ≤ p) → 2 ^ s.card ≤ ∏ p ∈ s, p := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert p s hp ih =>
      intro h
      rw [card_insert_of_notMem hp, pow_succ', prod_insert hp]
      exact Nat.mul_le_mul (h p (mem_insert_self p s)) (ih fun q hq => h q (mem_insert_of_mem hq))
  refine Nat.le_log_of_pow_le (by decide : 1 < 2) ?_
  exact (hprod N.primeFactors fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
    (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N))

lemma nat_log2_le_real_log_div {N : ℕ} (hN : 2 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow

lemma mainScale_pos {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) : 0 < mainScale N d := by
  unfold mainScale
  have hsf := singularFactor_pos N d
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have htot : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hlog := Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)
  positivity

lemma mainScale_ge_div {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    (1 / 2 : ℝ) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ mainScale N d := by
  unfold mainScale
  have hsf := singularFactor_pos N d
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have htot_pos : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htot_le : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
  have hlog_pos := Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (singularFactor_ge_half N d) hNpos.le)
    (by positivity) (mul_le_mul_of_nonneg_right htot_le (sq_nonneg _))

lemma d_le_rpow_thirtieth {N d : ℕ} (hd30 : d ^ 30 ≤ N) :
    (d : ℝ) ≤ (N : ℝ) ^ (1 / 30 : ℝ) := by
  have hd_pow : (d : ℝ) ^ (30 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hd30
  calc (d : ℝ) = ((d : ℝ) ^ (30 : ℕ)) ^ (1 / 30 : ℝ) := by
        rw [← Real.rpow_natCast (d : ℝ) 30, ← Real.rpow_mul (Nat.cast_nonneg d)]; norm_num
    _ ≤ (N : ℝ) ^ (1 / 30 : ℝ) := Real.rpow_le_rpow (by positivity) hd_pow (by norm_num)

/-- Uniform asymptotic `|li2 N / (N / log N) - 1| ≤ δ` for large `N`. -/
lemma li2_ratio_asymp {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      |li2 (N : ℝ) / ((N : ℝ) / Real.log (N : ℝ)) - 1| ≤ δ := by
  set η : ℝ := min (1 / 4) (δ / 2)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη14 : η ≤ 1 / 4 := min_le_left _ _
  have hηδ : η ≤ δ / 2 := min_le_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N₁, hN₁4, hN₁⟩ := exists_nat_log_pow_le_rpow (c := (η / 2) * Real.log 2)
    (α := η / 2) (by positivity) (by positivity) 1
  set N₂ : ℕ := max 4 (Nat.ceil (2 / η))
  refine ⟨max N₁ N₂, le_trans hN₁4 (le_max_left _ _), fun N hN => ?_⟩
  have hN4 : 4 ≤ N := hN₁4.trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hli_eq : li2 (N : ℝ) = ∫ u in (2 : ℝ)..(N : ℝ), (Real.log u)⁻¹ := PrimeBV.li2_eq_integral hNge2
  have hlb : (1 - η) * ((N : ℝ) / Real.log (N : ℝ)) ≤ li2 (N : ℝ) := by
    have hi2 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 (N : ℝ) :=
      (PrimeBV.continuousOn_inv_log (by norm_num)).intervalIntegrable_of_Icc hNge2
    have hmono : ∫ _u in (2 : ℝ)..(N : ℝ), (Real.log (N : ℝ))⁻¹ ≤
        ∫ u in (2 : ℝ)..(N : ℝ), (Real.log u)⁻¹ :=
      intervalIntegral.integral_mono_on hNge2 intervalIntegrable_const hi2
        fun u hu => inv_anti₀ (Real.log_pos (by linarith [hu.1])) (Real.log_le_log (by linarith [hu.1]) hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hli_eq] at hmono
    have hN2η : 2 / η ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have h2N : (2 : ℝ) ≤ η * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hN2η hη.le
      rwa [mul_div_cancel₀ _ hη.ne'] at h
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (1 - η) * (N : ℝ) ≤ (N : ℝ) - 2)
      (inv_nonneg.mpr hlogN.le)
    linarith [show (1 - η) * ((N : ℝ) / Real.log (N : ℝ)) = (1 - η) * (N : ℝ) * (Real.log (N : ℝ))⁻¹ by
      rw [div_eq_mul_inv]; ring]
  set M : ℝ := (N : ℝ) ^ (1 - η / 2)
  have hM_ge2 : 2 ≤ M := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) := by norm_num; exact hN4
    calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      _ ≤ M := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hM_leN : M ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by linarith : 1 - η / 2 ≤ 1)
  have hsplit : li2 (N : ℝ) = (∫ u in (2 : ℝ)..M, (Real.log u)⁻¹) + ∫ u in M..(N : ℝ), (Real.log u)⁻¹ := by
    rw [hli_eq]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((PrimeBV.continuousOn_inv_log (by norm_num)).intervalIntegrable_of_Icc hM_ge2)
      ((PrimeBV.continuousOn_inv_log (by linarith)).intervalIntegrable_of_Icc hM_leN)).symm
  have hI1 : ∫ u in (2 : ℝ)..M, (Real.log u)⁻¹ ≤ (η / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hi1 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 M :=
      (PrimeBV.continuousOn_inv_log (by norm_num)).intervalIntegrable_of_Icc hM_ge2
    have hle : ∫ u in (2 : ℝ)..M, (Real.log u)⁻¹ ≤ ∫ _u in (2 : ℝ)..M, (Real.log 2)⁻¹ :=
      intervalIntegral.integral_mono_on hM_ge2 hi1 intervalIntegrable_const
        fun u hu => inv_anti₀ hlog2 (Real.log_le_log (by norm_num) hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlog1 := hN₁ N ((le_max_left _ _).trans hN)
    rw [pow_one] at hlog1
    have hMbd : M * (Real.log 2)⁻¹ ≤ (η / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hlog2, show (η / 2) * ((N : ℝ) / Real.log (N : ℝ)) * Real.log 2 =
        ((η / 2) * Real.log 2) * (N : ℝ) / Real.log (N : ℝ) by ring, le_div_iff₀ hlogN]
      calc M * Real.log (N : ℝ) ≤ M * ((η / 2) * Real.log 2 * (N : ℝ) ^ (η / 2)) :=
            mul_le_mul_of_nonneg_left hlog1 (by positivity)
        _ = (η / 2) * Real.log 2 * ((N : ℝ) ^ (1 - η / 2) * (N : ℝ) ^ (η / 2)) := by dsimp [M]; ring
        _ = (η / 2) * Real.log 2 * (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    have h2pos : (0 : ℝ) ≤ 2 * (Real.log 2)⁻¹ := by positivity
    linarith
  have hI2 : ∫ u in M..(N : ℝ), (Real.log u)⁻¹ ≤ (1 / (1 - η / 2)) * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hlogM : Real.log M = (1 - η / 2) * Real.log (N : ℝ) := Real.log_rpow hNpos _
    have hlogM_pos : 0 < Real.log M := by rw [hlogM]; nlinarith
    have hi2 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume M (N : ℝ) :=
      (PrimeBV.continuousOn_inv_log (by linarith)).intervalIntegrable_of_Icc hM_leN
    have hle : ∫ u in M..(N : ℝ), (Real.log u)⁻¹ ≤ ∫ _u in M..(N : ℝ), (Real.log M)⁻¹ :=
      intervalIntegral.integral_mono_on hM_leN hi2 intervalIntegrable_const
        fun u hu => inv_anti₀ hlogM_pos (Real.log_le_log (by linarith) hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    calc ∫ u in M..(N : ℝ), (Real.log u)⁻¹ ≤ ((N : ℝ) - M) * (Real.log M)⁻¹ := hle
      _ ≤ (N : ℝ) * (Real.log M)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hlogM_pos.le)
      _ = (1 / (1 - η / 2)) * ((N : ℝ) / Real.log (N : ℝ)) := by rw [hlogM, mul_inv]; ring
  have hinv : 1 / (1 - η / 2) ≤ 1 + η := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsc : 0 < (N : ℝ) / Real.log (N : ℝ) := div_pos hNpos hlogN
  have hub : li2 (N : ℝ) ≤ (1 + 3 * η / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hinv hsc.le
    linarith
  have hlo := (le_div_iff₀ hsc).mpr hlb
  have hhi := (div_le_iff₀ hsc).mpr hub
  rw [abs_le]; constructor <;> linarith

/-! ### 2. Non-Squarefree Rough Candidate Bound -/

private lemma shiftedCand_modEq {N d a m : ℕ} (hN : 4 ≤ N) (hdN : d ≤ N) (ha : a < d)
    (hm : m ∈ shiftedCand N d a) : m ≡ N - a [MOD d] := by
  rcases mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases mem_filter.mp hp with ⟨hIcc, _, hpmod, _⟩
  have hpN : p ≤ N := by have := (mem_Icc.mp hIcc).2; omega
  have hpa : p ≡ a [MOD d] := by change p % d = a % d; rw [Nat.mod_eq_of_lt ha]; exact hpmod
  have hadd : (N - p) + p ≡ (N - a) + a [MOD d] := by
    rw [Nat.sub_add_cancel hpN, Nat.sub_add_cancel (by omega : a ≤ N)]
  exact Nat.ModEq.add_right_cancel hpa hadd

private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ r ∈ Icc a b, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  by_cases hab : a ≤ b
  · have hle : ∑ r ∈ Icc a b, (1 : ℝ) / (r : ℝ) ^ 2 ≤
        ∑ r ∈ Icc a b, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := sum_le_sum fun r hr => by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ha.trans (mem_Icc.mp hr).1
      rw [show 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / ((r : ℝ) * ((r : ℝ) - 1)) by
        field_simp [show (r : ℝ) ≠ 0 by linarith, show (r : ℝ) - 1 ≠ 0 by linarith]; ring]
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    have htele : ∀ k : ℕ, a ≤ k →
        ∑ r ∈ Icc a k, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) = 1 / ((a : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIcc : Icc a (m + 1) = insert (m + 1) (Icc a m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp only [mem_Icc, not_and, not_le]; omega), ih]; push_cast; ring
    rw [htele b hab] at hle
    have hbpos : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · rw [Icc_eq_empty hab, sum_empty]; exact one_div_nonneg.mpr (by linarith)

/-- Uniform upper bound on non-squarefree `N^{t0}`-rough shifted primes via `square_hits_le`. -/
theorem nonSquarefree_rough_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ, ∀ N d a : ℕ,
      N₁ ≤ N → 1 ≤ d → d ^ 30 ≤ N → a < d → Nat.Coprime a d → Nat.Coprime (N - a) d →
      ((roughNonSqfreeCand N d a).card : ℝ) ≤
        C * ((N : ℝ) / ((d : ℝ) * (N : ℝ) ^ t0) + Real.sqrt (N : ℝ)) := by
  refine ⟨2, by norm_num, 65536, fun N d a hN hd1 hd30 ha _ hcop2 => ?_⟩
  have hN4 : 4 ≤ N := by omega
  have hdN : d ≤ N := (Nat.le_self_pow (by decide : 30 ≠ 0) d).trans hd30
  have hNt0_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ t0 := by
    have hN65 : (2 : ℝ) ^ (16 : ℕ) ≤ (N : ℝ) := by norm_num; exact hN
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (((16 : ℕ) : ℝ) * t0) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold t0; norm_num)
      _ = ((2 : ℝ) ^ (16 : ℕ)) ^ t0 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (N : ℝ) ^ t0 := Real.rpow_le_rpow (by positivity) hN65 (by unfold t0; norm_num)
  set R0 : ℕ := Nat.ceil ((N : ℝ) ^ t0)
  have hR0_ge2 : 2 ≤ R0 := by exact_mod_cast hNt0_ge2.trans (Nat.le_ceil _)
  set Rset : Finset ℕ := (Icc R0 (Nat.sqrt N)).filter (fun r => Nat.Coprime d r)
  have hsub : roughNonSqfreeCand N d a ⊆
      Rset.biUnion (fun r => (range (N + 1)).filter (fun m => (m ≡ N - a [MOD d]) ∧ r ^ 2 ∣ m)) := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hmR, hnsq⟩
    rcases mem_filter.mp hmR with ⟨hmsh, hrough⟩
    have hbd := shiftedCand_mem_bounds hN4 hmsh
    have hcop := shiftedCand_coprime_mul hN4 hdN ha hcop2 hmsh
    have hmod := shiftedCand_modEq hN4 hdN ha hmsh
    have hex : ∃ r : ℕ, r.Prime ∧ r * r ∣ m := by
      by_contra h; push Not at h; exact hnsq (Nat.squarefree_iff_prime_squarefree.mpr fun r hr => h r hr)
    rcases hex with ⟨r, hrP, hrr⟩
    have hrm : r ∣ m := dvd_trans (dvd_mul_left r r) hrr
    have hr_pf : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hrm, by omega⟩
    exact mem_biUnion.mpr ⟨r,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr (hrough r hr_pf),
        Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega) hrr).trans hbd.2.2.le)⟩,
        ((hcop.coprime_dvd_right (dvd_mul_left d N)).coprime_dvd_left hrm).symm⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega), hmod, by simpa [sq] using hrr⟩⟩
  have hcard_nat : (roughNonSqfreeCand N d a).card ≤ ∑ r ∈ Rset, (N / (d * r ^ 2) + 1) :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun r hr =>
      ExceptionalModuli.square_hits_le N d (N - a) r (mem_filter.mp hr).2))
  have hcard_R : ((roughNonSqfreeCand N d a).card : ℝ) ≤
      ∑ r ∈ Icc R0 (Nat.sqrt N), ((N : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2) + 1) := by
    have h1 : ((roughNonSqfreeCand N d a).card : ℝ) ≤ ∑ r ∈ Rset, (((N / (d * r ^ 2) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hcard_nat
    exact h1.trans ((sum_le_sum fun r _ => by
        have hd : ((N / (d * r ^ 2) : ℕ) : ℝ) ≤ (N : ℝ) / ((d * r ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        push_cast at hd; linarith).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity))
  rw [sum_add_distrib] at hcard_R
  have hsum1 : ∑ r ∈ Icc R0 (Nat.sqrt N), (N : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2) ≤
      2 * ((N : ℝ) / ((d : ℝ) * (N : ℝ) ^ t0)) := by
    have hfac : ∑ r ∈ Icc R0 (Nat.sqrt N), (N : ℝ) / ((d : ℝ) * (r : ℝ) ^ 2) =
        ((N : ℝ) / (d : ℝ)) * ∑ r ∈ Icc R0 (Nat.sqrt N), (1 : ℝ) / (r : ℝ) ^ 2 := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    have hinv : 1 / ((R0 : ℝ) - 1) ≤ 2 / (N : ℝ) ^ t0 := by
      have : (N : ℝ) ^ t0 ≤ (R0 : ℝ) := Nat.le_ceil _
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    rw [hfac]
    calc ((N : ℝ) / (d : ℝ)) * ∑ r ∈ Icc R0 (Nat.sqrt N), (1 : ℝ) / (r : ℝ) ^ 2
        ≤ ((N : ℝ) / (d : ℝ)) * (1 / ((R0 : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le R0 (Nat.sqrt N) hR0_ge2) (by positivity)
      _ ≤ ((N : ℝ) / (d : ℝ)) * (2 / (N : ℝ) ^ t0) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * ((N : ℝ) / ((d : ℝ) * (N : ℝ) ^ t0)) := by ring
  have hsum2 : ∑ _r ∈ Icc R0 (Nat.sqrt N), (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have hle : (Icc R0 (Nat.sqrt N)).card ≤ Nat.sqrt N := by rw [Nat.card_Icc]; omega
    exact (by exact_mod_cast hle : ((Icc R0 (Nat.sqrt N)).card : ℝ) ≤ (Nat.sqrt N : ℝ)).trans
      (Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N))
  have hsqrt_nn := Real.sqrt_nonneg (N : ℝ)
  linarith

/-- Corollary: `576 * (roughNonSqfreeCand N d a).card ≤ η * mainScale N d` uniformly for large `N`. -/
theorem nonSquarefree_rough_small (η : ℝ) (hη : 0 < η) :
    ∃ N₁ : ℕ, ∀ N d a : ℕ,
      N₁ ≤ N → 1 ≤ d → d ^ 30 ≤ N → a < d → Nat.Coprime a d → Nat.Coprime (N - a) d →
      576 * ((roughNonSqfreeCand N d a).card : ℝ) ≤ η * mainScale N d := by
  obtain ⟨C, hC, N₀, hbd⟩ := nonSquarefree_rough_bound
  obtain ⟨Na, hNa4, hNa⟩ := exists_nat_log_pow_le_rpow (c := η / (4608 * C)) (α := t0)
    (by positivity) (by unfold t0; norm_num) 2
  obtain ⟨Nb, _, hNb⟩ := exists_nat_log_pow_le_rpow (c := η / (4608 * C)) (α := 7 / 15)
    (by positivity) (by norm_num) 2
  refine ⟨max N₀ (max Na Nb), fun N d a hN hd1 hd30 ha hcop1 hcop2 => ?_⟩
  have hN_a : Na ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hNa4.trans hN_a
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1 := hbd N d a ((le_max_left _ _).trans hN) hd1 hd30 ha hcop1 hcop2
  have hpart1 : 576 * C * ((N : ℝ) / ((d : ℝ) * (N : ℝ) ^ t0)) ≤
      (η / 4) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    have hmul : 2304 * C * (Real.log (N : ℝ)) ^ 2 ≤ (η / 2) * (N : ℝ) ^ t0 := by
      have h := mul_le_mul_of_nonneg_left (hNa N hN_a) (by positivity : 0 ≤ 2304 * C)
      have hid : 2304 * C * (η / (4608 * C) * (N : ℝ) ^ t0) = (η / 2) * (N : ℝ) ^ t0 := by
        field_simp [hC.ne']; ring
      linarith
    rw [show 576 * C * ((N : ℝ) / ((d : ℝ) * (N : ℝ) ^ t0)) = ((N : ℝ) / (d : ℝ)) * (576 * C / (N : ℝ) ^ t0) by ring,
      show (η / 4) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) =
        ((N : ℝ) / (d : ℝ)) * ((η / 4) / (Real.log (N : ℝ)) ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos _) (sq_pos_of_pos hlog)]
    have hnn : 0 ≤ η * (N : ℝ) ^ t0 := by positivity
    linarith
  have hpart2 : 576 * C * Real.sqrt (N : ℝ) ≤
      (η / 4) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    have hmul : 2304 * C * (Real.log (N : ℝ)) ^ 2 ≤ (η / 2) * (N : ℝ) ^ (7 / 15 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (hNb N (((le_max_right _ _).trans (le_max_right _ _)).trans hN))
        (by positivity : 0 ≤ 2304 * C)
      have hid : 2304 * C * (η / (4608 * C) * (N : ℝ) ^ (7 / 15 : ℝ)) = (η / 2) * (N : ℝ) ^ (7 / 15 : ℝ) := by
        field_simp [hC.ne']; ring
      linarith
    rw [le_div_iff₀ (mul_pos hdpos (sq_pos_of_pos hlog)), Real.sqrt_eq_rpow]
    calc 576 * C * (N : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)
        = (N : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) * (576 * C * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 30 : ℝ) * ((η / 8) * (N : ℝ) ^ (7 / 15 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (d_le_rpow_thirtieth hd30) (by positivity))
            (by linarith) (by positivity) (by positivity)
      _ = (η / 8) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 30 : ℝ) * (N : ℝ) ^ (7 / 15 : ℝ)) := by ring
      _ = (η / 8) * (N : ℝ) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
            show (1 / 2 : ℝ) + 1 / 30 + 7 / 15 = 1 by norm_num, Real.rpow_one]
      _ ≤ (η / 4) * (N : ℝ) := by nlinarith
  have htot : 576 * ((roughNonSqfreeCand N d a).card : ℝ) ≤
      η * ((1 / 2 : ℝ) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
    have : (η / 4) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) +
        (η / 4) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) =
        η * ((1 / 2 : ℝ) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
    linarith
  exact htot.trans (mul_le_mul_of_nonneg_left (mainScale_ge_div (by omega) hd1) hη.le)

/-! ### 3. Arbitrary-Mass BJS Linear Sieve Wrappers and Uniform Lyapunov Bound -/

noncomputable def bjsLyapBound : ℝ :=
  ∑' n : ℕ, tauPrimeBJS constDecaySeq (1 / 74) n

private lemma tauPrimeBJS_mono_eps {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    ∀ n : ℕ, tauPrimeBJS constDecaySeq ε₁ n ≤ tauPrimeBJS constDecaySeq ε₂ n
  | 0 => le_rfl
  | 1 => le_rfl
  | n + 2 => by
    have ih := tauPrimeBJS_mono_eps hε₁ hε (n + 1)
    have hc : ∀ m, 1 ≤ m → 0 ≤ constDecaySeq m := fun _ _ => by unfold constDecaySeq; norm_num
    have hprev := tauPrimeBJS_nonneg hε₁ hc (n + 1)
    have hk2 : 0 ≤ kappa2 := by unfold kappa2; norm_num
    have hg2 : 0 ≤ gammaBJS 2 := by rw [gammaBJS_two]; exact (Real.exp_pos _).le
    have hcoeff_nn : 0 ≤ kappa2 + (gammaBJS 2 + kappa2) * ε₁ := by positivity
    have hc2_nn : 0 ≤ (constDecaySeq (n + 2)) ^ (n + 1) := pow_nonneg (hc (n + 2) (by omega)) _
    rw [tauPrimeBJS, tauPrimeBJS]
    have h1 := mul_le_mul ih (by nlinarith : kappa2 + (gammaBJS 2 + kappa2) * ε₁ ≤
      kappa2 + (gammaBJS 2 + kappa2) * ε₂) hcoeff_nn (hprev.trans ih)
    nlinarith

lemma bjsLyapBound_nonneg : 0 ≤ bjsLyapBound :=
  tsum_nonneg fun n => tauPrimeBJS_nonneg (by norm_num) (fun _ _ => by unfold constDecaySeq; norm_num) n

private lemma tsum_comp_le_tsum_of_nonneg_sd {f : ℕ → ℝ} {φ : ℕ → ℕ}
    (hf : Summable f) (hf_nn : ∀ n, 0 ≤ f n) (hφ : Function.Injective φ) :
    ∑' k : ℕ, f (φ k) ≤ ∑' n : ℕ, f n := by
  refine le_of_tendsto (hf.comp_injective hφ).hasSum (Eventually.of_forall fun S => ?_)
  change ∑ b ∈ S, f (φ b) ≤ ∑' n, f n
  rw [← sum_image (f := f) (fun _ _ _ _ h => hφ h)]
  exact hf.sum_le_tsum (S.image φ) (fun n _ => hf_nn n)

private lemma C_bjs_le_lyapBound_aux {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) {φ : ℕ → ℕ}
    (hφ : Function.Injective φ) (hsum : Summable (fun k => tauBJS constDecaySeq ε (φ k))) :
    ∑' k : ℕ, tauBJS constDecaySeq ε (φ k) ≤ bjsLyapBound := by
  have htop := tauPrimeBJS_summable (by norm_num) le_rfl validDecaySeq_const
  have hhc : ∀ m, 1 ≤ m → 0 ≤ constDecaySeq m := fun _ _ => by unfold constDecaySeq; norm_num
  exact (hsum.tsum_le_tsum (fun k => (tauBJS_le_tauPrimeBJS hε0 hε hhc _).trans
      (tauPrimeBJS_mono_eps hε0.le hε _)) (htop.comp_injective hφ)).trans
    (tsum_comp_le_tsum_of_nonneg_sd htop (fun n => tauPrimeBJS_nonneg (by norm_num) hhc n) hφ)

lemma C1_bjs_le_lyapBound {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) :
    C1_bjs constDecaySeq ε ≤ bjsLyapBound :=
  C_bjs_le_lyapBound_aux hε0 hε (fun _ _ h => by omega) (tauBJS_odd_summable hε0 hε validDecaySeq_const)

lemma C2_bjs_le_lyapBound {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) :
    C2_bjs constDecaySeq ε ≤ bjsLyapBound :=
  C_bjs_le_lyapBound_aux hε0 hε (fun _ _ h => by omega) (tauBJS_even_summable hε0 hε validDecaySeq_const)

lemma exp_two_mul_h_bjs_le_one {s : ℝ} (hs : 0 ≤ s) : Real.exp 2 * h_bjs s ≤ 1 := by
  have hanti : h_bjs s ≤ Real.exp (-2) := by
    simpa [h_bjs_of_le_two (by norm_num : (0 : ℝ) ≤ 2)] using h_bjs_antitone hs
  calc Real.exp 2 * h_bjs s ≤ Real.exp 2 * Real.exp (-2) := mul_le_mul_of_nonneg_left hanti (Real.exp_pos 2).le
    _ = 1 := by rw [← Real.exp_add]; simp

noncomputable def riRemX (I : Finset ℕ) (a g : ℕ → ℝ) (X : ℝ)
    (Q P' : Finset ℕ) (W : Finset ℕ → Prop) [DecidablePred W] : ℝ :=
  ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
    |sieveDivMass I a (∏ p ∈ S ∪ T, p) - g (∏ p ∈ S ∪ T, p) * X|

lemma primeFactors_prod_of_prime_sd {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).primeFactors = R := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (mem_insert_of_mem hq)
    rw [prod_insert hps, Nat.primeFactors_mul hp.ne_zero (prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero),
      hp.primeFactors, ih hs, insert_eq]

private lemma prod_primes_dvd_iff_sd {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) (n : ℕ) :
    (∏ p ∈ R, p) ∣ n ↔ ∀ p ∈ R, p ∣ n := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [prod_insert hps]
    constructor
    · intro h q hq
      rcases mem_insert.mp hq with rfl | hqs
      · exact dvd_trans (dvd_mul_right _ _) h
      · exact (ih hs).mp (dvd_trans (dvd_mul_left _ p) h) q hqs
    · intro h
      exact hcop.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self p s))
        ((ih hs).mpr fun q hq => h q (mem_insert_of_mem hq))

private lemma gProd_eq_self_of_prime_sd (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : gProd g p = g p := by
  unfold gProd; rw [hp.primeFactors, prod_singleton]

private lemma gProd_mul_union_sd {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (g : ℕ → ℝ) {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ P') :
    gProd g (∏ p ∈ S ∪ T, p) = (∏ q ∈ S, gProd g q) * (∏ p ∈ T, gProd g p) := by
  have hST_pr : ∀ p ∈ S ∪ T, p.Prime := fun p hp => hprime p (union_subset_union hS hT hp)
  unfold gProd
  rw [primeFactors_prod_of_prime_sd hST_pr,
    prod_union (disjoint_of_subset_left hS (disjoint_of_subset_right hT hdisj))]
  congr 1
  · exact prod_congr rfl fun q hq => by rw [(hprime q (mem_union_left P' (hS hq))).primeFactors, prod_singleton]
  · exact prod_congr rfl fun p hp => by rw [(hprime p (mem_union_right Q (hT hp))).primeFactors, prod_singleton]

private lemma sieveV_gProd_eq_sd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (g : ℕ → ℝ) :
    sieveV (gProd g) P = eulerProd g P :=
  prod_congr rfl fun p hp => by rw [gProd_eq_self_of_prime_sd g (hP p hp)]

private lemma allLevelsMertensCond_gProd_sd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} {K : ℝ} (h : AllLevelsMertensCond g P K) : AllLevelsMertensCond (gProd g) P K := by
  intro w z₁ hw hwz
  have hVeq : ∀ x : ℝ, sieveV (gProd g) (P.filter (fun p : ℕ => (p : ℝ) < x)) =
      sieveV g (P.filter (fun p : ℕ => (p : ℝ) < x)) := fun x =>
    prod_congr rfl fun p hp => by rw [gProd_eq_self_of_prime_sd g (hP p (filter_subset _ P hp))]
  simpa [hVeq] using h hw hwz

private lemma presieve_indicator_eq_sd (Q : Finset ℕ) (n : ℕ) :
    (if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) =
      ∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * (if ∀ q ∈ S, q ∣ n then 1 else 0) := by
  have hprod : (if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) =
      ∏ q ∈ Q, (1 + -(if q ∣ n then (1 : ℝ) else 0)) := by
    split_ifs with hQ
    · symm; exact prod_eq_one fun q hq => by simp [hQ q hq]
    · push Not at hQ; rcases hQ with ⟨q, hqQ, hqn⟩; symm; exact prod_eq_zero hqQ (by simp [hqn])
  rw [hprod, prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_neg]
  split_ifs with hS
  · rw [prod_eq_one fun q hq => by simp [hS q hq], mul_one]
  · rw [mul_zero]; push Not at hS; rcases hS with ⟨q, hqS, hqn⟩; rw [prod_eq_zero hqS (by simp [hqn]), mul_zero]

private lemma presieve_count_split_sd (I Q P' : Finset ℕ) (a : ℕ → ℝ) :
    sieveCount I a (Q ∪ P') =
      ∑ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        (if P'.filter (fun p => p ∣ n) = ∅ then (1 : ℝ) else 0)) := by
  unfold sieveCount; rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  have hiff : (∀ p ∈ Q ∪ P', ¬ p ∣ n) ↔ (∀ q ∈ Q, ¬ q ∣ n) ∧ P'.filter (fun p => p ∣ n) = ∅ := by
    simp [eq_empty_iff_forall_notMem, mem_filter, mem_union, or_imp, forall_and]
  by_cases hQ : ∀ q ∈ Q, ¬ q ∣ n <;> by_cases hP : P'.filter (fun p => p ∣ n) = ∅
  · have hQP : ∀ p ∈ Q ∪ P', ¬ p ∣ n := hiff.mpr ⟨hQ, hP⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hQP h), ite_eq_left_iff.mpr (fun h => absurd hQ h),
      ite_eq_left_iff.mpr (fun h => absurd hP h)]; ring
  · have hQP : ¬ ∀ p ∈ Q ∪ P', ¬ p ∣ n := fun h => hP (hiff.mp h).2
    rw [ite_eq_right_iff.mpr (fun h => absurd h hQP), ite_eq_left_iff.mpr (fun h => absurd hQ h),
      ite_eq_right_iff.mpr (fun h => absurd h hP)]; ring
  · have hQP : ¬ ∀ p ∈ Q ∪ P', ¬ p ∣ n := fun h => hQ (hiff.mp h).1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hQP), ite_eq_right_iff.mpr (fun h => absurd h hQ),
      ite_eq_left_iff.mpr (fun h => absurd hP h)]; ring
  · have hQP : ¬ ∀ p ∈ Q ∪ P', ¬ p ∣ n := fun h => hQ (hiff.mp h).1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hQP), ite_eq_right_iff.mpr (fun h => absurd h hQ),
      ite_eq_right_iff.mpr (fun h => absurd h hP)]; ring

private lemma presieve_rosser_iwaniec_split_X (I Q P' : Finset ℕ) (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) (X : ℝ) (W : Finset ℕ → Prop) [DecidablePred W]
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) :
    ∑ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter W, (-1 : ℝ) ^ T.card) =
      sieveV (gProd g) Q *
        (∑ T ∈ P'.powerset.filter W, (-1 : ℝ) ^ T.card * ∏ p ∈ T, gProd g p) * X +
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card *
          (sieveDivMass I a (∏ p ∈ S ∪ T, p) - gProd g (∏ p ∈ S ∪ T, p) * X) := by
  have h1 : ∀ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter W, (-1 : ℝ) ^ T.card) =
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        if ∀ p ∈ S ∪ T, p ∣ n then (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * a n else 0 := by
    intro n _
    rw [presieve_indicator_eq_sd Q n, sum_mul, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    have hsplit_T : ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter W, (-1 : ℝ) ^ T.card =
        ∑ T ∈ P'.powerset.filter W, if ∀ p ∈ T, p ∣ n then (-1 : ℝ) ^ T.card else 0 := by
      rw [← sum_subset (filter_subset_filter W (powerset_mono.mpr (filter_subset (fun p => p ∣ n) P')))]
      · refine sum_congr rfl fun T hT => ?_
        have hT' : ∀ p ∈ T, p ∣ n := fun p hp => (mem_filter.mp (mem_powerset.mp (mem_filter.mp hT).1 hp)).2
        rw [ite_eq_left_iff.mpr (fun h => absurd hT' h)]
      · intro T hT hnT
        split_ifs with hTdvd
        · exfalso; apply hnT; rw [mem_filter, mem_powerset] at hT ⊢
          exact ⟨fun p hp => mem_filter.mpr ⟨hT.1 hp, hTdvd p hp⟩, hT.2⟩
        · rfl
    rw [hsplit_T, mul_sum, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    have hiff : (∀ p ∈ S ∪ T, p ∣ n) ↔ (∀ q ∈ S, q ∣ n) ∧ (∀ p ∈ T, p ∣ n) := by
      simp [mem_union, or_imp, forall_and]
    by_cases hS : ∀ q ∈ S, q ∣ n <;> by_cases hT : ∀ p ∈ T, p ∣ n
    · have hST : ∀ p ∈ S ∪ T, p ∣ n := hiff.mpr ⟨hS, hT⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hS h), ite_eq_left_iff.mpr (fun h => absurd hT h),
        ite_eq_left_iff.mpr (fun h => absurd hST h)]; ring
    · have hST : ¬ ∀ p ∈ S ∪ T, p ∣ n := fun h => hT (hiff.mp h).2
      rw [ite_eq_left_iff.mpr (fun h => absurd hS h), ite_eq_right_iff.mpr (fun h => absurd h hT),
        ite_eq_right_iff.mpr (fun h => absurd h hST)]; ring
    · have hST : ¬ ∀ p ∈ S ∪ T, p ∣ n := fun h => hS (hiff.mp h).1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hS), ite_eq_left_iff.mpr (fun h => absurd hT h),
        ite_eq_right_iff.mpr (fun h => absurd h hST)]; ring
    · have hST : ¬ ∀ p ∈ S ∪ T, p ∣ n := fun h => hS (hiff.mp h).1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hS), ite_eq_right_iff.mpr (fun h => absurd h hT),
        ite_eq_right_iff.mpr (fun h => absurd h hST)]; ring
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∑ S ∈ Q.powerset, ∑ n ∈ I, ∑ T ∈ P'.powerset.filter W,
        (if ∀ p ∈ S ∪ T, p ∣ n then (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * a n else 0) =
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W, (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card *
        (gProd g (∏ p ∈ S ∪ T, p) * X +
          (sieveDivMass I a (∏ p ∈ S ∪ T, p) - gProd g (∏ p ∈ S ∪ T, p) * X)) := by
    refine sum_congr rfl fun S hS => ?_
    rw [sum_comm]
    refine sum_congr rfl fun T hT => ?_
    have hST_pr : ∀ p ∈ S ∪ T, p.Prime := fun p hp =>
      hprime p (union_subset_union (mem_powerset.mp hS) (mem_powerset.mp (mem_filter.mp hT).1) hp)
    have hdvd : ∀ n : ℕ, (∀ p ∈ S ∪ T, p ∣ n) ↔ (∏ p ∈ S ∪ T, p) ∣ n := fun n =>
      (prod_primes_dvd_iff_sd hST_pr n).symm
    have hsum_eq : (∑ n ∈ I, if ∀ p ∈ S ∪ T, p ∣ n then (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * a n else 0) =
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * sieveDivMass I a (∏ p ∈ S ∪ T, p) := by
      unfold sieveDivMass; rw [sum_filter, mul_sum]
      refine sum_congr rfl fun n _ => by simp only [hdvd n]; split_ifs <;> ring
    rw [hsum_eq]; ring
  rw [h2]
  simp_rw [mul_add, sum_add_distrib]
  congr 1
  have hmain : ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * (gProd g (∏ p ∈ S ∪ T, p) * X) =
      (∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * ∏ q ∈ S, gProd g q) *
        (∑ T ∈ P'.powerset.filter W, (-1 : ℝ) ^ T.card * ∏ p ∈ T, gProd g p) * X := by
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun S hS => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun T hT => ?_
    rw [gProd_mul_union_sd hdisj hprime g (mem_powerset.mp hS) (mem_powerset.mp (mem_filter.mp hT).1)]; ring
  rw [hmain, sieveV_eq_sum_powerset]

private lemma sum_ri_rem_abs_le (I Q P' : Finset ℕ) (a g : ℕ → ℝ) (X : ℝ)
    (W : Finset ℕ → Prop) [DecidablePred W] :
    |∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
      (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card *
        (sieveDivMass I a (∏ p ∈ S ∪ T, p) - g (∏ p ∈ S ∪ T, p) * X)| ≤
      riRemX I a g X Q P' W := by
  unfold riRemX
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => by simp [abs_mul, abs_pow]))

lemma upper_explicit_with_X {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {X z D ε : ℝ}
    (hX : 0 ≤ X) (hz : 1 < z) (hDz : z ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (ha : ∀ n ∈ I, 0 ≤ a n) (hprime : ∀ p ∈ Q ∪ P', p.Prime)
    (hQ_V : 0 ≤ eulerProd g Q) (hP'_lt : ∀ p ∈ P', (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1) (hCond : AllLevelsMertensCond g P' (1 + ε)) :
    let s := Real.log D / Real.log z
    sieveCount I a (Q ∪ P') ≤
      (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
          X * eulerProd g (Q ∪ P') + riRemX I a (gProd g) X Q P' (DPlus D) := by
  intro s
  have hP'_pr : ∀ p ∈ P', p.Prime := fun p hp => hprime p (mem_union_right Q hp)
  have hQ_pr : ∀ q ∈ Q, q.Prime := fun q hq => hprime q (mem_union_left P' hq)
  have hP'_pos : ∀ p ∈ P', 1 ≤ p := fun p hp => (hP'_pr p hp).one_le
  have hP'_bd : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < z := fun p hp => ⟨(hP'_pr p hp).two_le, hP'_lt p hp⟩
  have hg_prod : ∀ p ∈ P', 0 ≤ gProd g p ∧ gProd g p ≤ 1 := fun p hp => by
    rw [gProd_eq_self_of_prime_sd g (hP'_pr p hp)]; exact hg p hp
  have hs_ge1 : 1 ≤ s := (one_le_div (Real.log_pos hz)).mpr (Real.log_le_log (by linarith) hDz)
  have hpw : sieveCount I a (Q ∪ P') ≤
      ∑ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter (DPlus D), (-1 : ℝ) ^ T.card) := by
    rw [presieve_count_split_sd]
    refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (ha n hn)
    by_cases hQ : ∀ q ∈ Q, ¬ q ∣ n
    · rw [ite_eq_left_iff.mpr (fun h => absurd hQ h), one_mul, one_mul]
      exact rosser_iwaniec_pointwise_upper (P'.filter (fun p => p ∣ n)) D
        (fun p hp => hP'_pos p (filter_subset _ P' hp)) (by linarith)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hQ), zero_mul, zero_mul]
  have hsplit := presieve_rosser_iwaniec_split_X I Q P' hdisj a g X (DPlus D) hprime
  rw [ri_main_term_upper_eq (gProd g) D P' hP'_pos] at hsplit
  have hT_Icc : ∑ k ∈ Icc 1 P'.card, T_sum (gProd g) (2 * k - 1) D P' =
      ∑ k ∈ range P'.card, T_sum (gProd g) (2 * k + 1) D P' :=
    sum_bij (fun k _ => k - 1) (fun k hk => by rw [mem_Icc] at hk; rw [mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h => by rw [mem_Icc] at hk₁ hk₂; omega)
      (fun k hk => ⟨k + 1, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hk; omega⟩, by omega⟩)
      (fun k hk => by rw [mem_Icc] at hk; congr 1; omega)
  have hT_ub : ∑ k ∈ range P'.card, T_sum (gProd g) (2 * k + 1) D P' ≤
      sieveV (gProd g) P' *
        ((∑' k : ℕ, fHat (2 * k + 1) s) + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) := by
    have h1 : ∑ k ∈ range P'.card, T_sum (gProd g) (2 * k + 1) D P' ≤
        sieveV (gProd g) P' * (∑ k ∈ range P'.card, fHat (2 * k + 1) s +
          ∑ k ∈ range P'.card, E_bjs (1 + ε) (2 * k + 1) s) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun k _ => T_sum_le_fHat_add_E_bjs (by omega) hz (by simp [hDz])
        hP'_bd hg_prod (by linarith) (allLevelsMertensCond_gProd_sd hP'_pr hCond)
    have hf_sum := (fHat_odd_summable hs_ge1).sum_le_tsum (range P'.card) (fun _ _ => fHat_nonneg _ _)
    have hE_sum : ∑ k ∈ range P'.card, E_bjs (1 + ε) (2 * k + 1) s ≤
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
      have hτ := (tauBJS_odd_summable hε0 hε validDecaySeq_const).sum_le_tsum (range P'.card)
        (fun _ _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _)
      calc ∑ k ∈ range P'.card, E_bjs (1 + ε) (2 * k + 1) s
          ≤ ∑ k ∈ range P'.card, ε * tauBJS constDecaySeq ε (2 * k + 1) * Real.exp 2 * h_bjs s :=
            sum_le_sum fun _ _ => E_bjs_le_tauBJS hε0 hε validDecaySeq_const _ s (by omega) hs_ge1
        _ = ε * (∑ k ∈ range P'.card, tauBJS constDecaySeq ε (2 * k + 1)) * Real.exp 2 * h_bjs s := by
            rw [← sum_mul, ← sum_mul, ← mul_sum]
        _ ≤ ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hτ hε0.le) (Real.exp_pos 2).le) (h_bjs_nonneg s)
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (sieveV_nonneg fun p hp => (hg_prod p hp).2))
  have hF_eq : 1 + ∑' k : ℕ, fHat (2 * k + 1) s = buchstabF cBuchstab s := by
    rw [(External.buchstabSeriesPremise_proved.1 s hs_ge1).tsum_eq]; ring
  have hrem := (abs_le.mp (sum_ri_rem_abs_le I Q P' a (gProd g) X (DPlus D))).2
  have hbr : sieveV (gProd g) P' + ∑ k ∈ Icc 1 P'.card, T_sum (gProd g) (2 * k - 1) D P' ≤
      eulerProd g P' * (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) := by
    rw [hT_Icc, ← hF_eq, ← sieveV_gProd_eq_sd hP'_pr g]; linarith
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr hQ_V) hX
  rw [eulerProd_union_disjoint g Q P' hdisj]; rw [sieveV_gProd_eq_sd hQ_pr g] at hsplit; linarith

lemma lower_explicit_with_X {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {X z D ε : ℝ}
    (hX : 0 ≤ X) (hz : 1 < z) (hDz : z ^ 2 ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (ha : ∀ n ∈ I, 0 ≤ a n) (hprime : ∀ p ∈ Q ∪ P', p.Prime)
    (hQ_V : 0 ≤ eulerProd g Q) (hP'_lt : ∀ p ∈ P', (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1) (hCond : AllLevelsMertensCond g P' (1 + ε)) :
    let s := Real.log D / Real.log z
    (buchstabf cBuchstab s - ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
        X * eulerProd g (Q ∪ P') - riRemX I a (gProd g) X Q P' (DMinus D) ≤
    sieveCount I a (Q ∪ P') := by
  intro s
  have hP'_pr : ∀ p ∈ P', p.Prime := fun p hp => hprime p (mem_union_right Q hp)
  have hQ_pr : ∀ q ∈ Q, q.Prime := fun q hq => hprime q (mem_union_left P' hq)
  have hP'_pos : ∀ p ∈ P', 1 ≤ p := fun p hp => (hP'_pr p hp).one_le
  have hP'_bd : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < z := fun p hp => ⟨(hP'_pr p hp).two_le, hP'_lt p hp⟩
  have hg_prod : ∀ p ∈ P', 0 ≤ gProd g p ∧ gProd g p ≤ 1 := fun p hp => by
    rw [gProd_eq_self_of_prime_sd g (hP'_pr p hp)]; exact hg p hp
  have hs_ge2 : 2 ≤ s := (le_div_iff₀ (Real.log_pos hz)).mpr <| by
    have h1 := Real.log_le_log (by positivity : 0 < z ^ 2) hDz
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hs_ge1 : 1 ≤ s := by linarith
  have hpw : ∑ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter (DMinus D), (-1 : ℝ) ^ T.card) ≤
      sieveCount I a (Q ∪ P') := by
    rw [presieve_count_split_sd]
    refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (ha n hn)
    by_cases hQ : ∀ q ∈ Q, ¬ q ∣ n
    · rw [ite_eq_left_iff.mpr (fun h => absurd hQ h), one_mul, one_mul]
      have hcast : ((∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter (DMinus D),
            (-1 : ℤ) ^ T.card : ℤ) : ℝ) ≤
          ((if P'.filter (fun p => p ∣ n) = ∅ then (1 : ℤ) else 0 : ℤ) : ℝ) :=
        Int.cast_le.mpr (rosser_iwaniec_pointwise_lower (P'.filter (fun p => p ∣ n)) D
          (fun p hp => hP'_pos p (filter_subset _ P' hp)) (by nlinarith))
      push_cast at hcast
      simpa [apply_ite (Int.cast : ℤ → ℝ)] using hcast
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hQ), zero_mul, zero_mul]
  have hsplit := presieve_rosser_iwaniec_split_X I Q P' hdisj a g X (DMinus D) hprime
  rw [ri_main_term_lower_eq (gProd g) D P' hP'_pos] at hsplit
  have hIcc_eq : ∀ φ : ℕ → ℝ, ∑ k ∈ Icc 1 P'.card, φ (2 * k) = ∑ k ∈ range P'.card, φ (2 * (k + 1)) := fun φ =>
    sum_bij (fun k _ => k - 1) (fun k hk => by rw [mem_Icc] at hk; rw [mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h => by rw [mem_Icc] at hk₁ hk₂; omega)
      (fun k hk => ⟨k + 1, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hk; omega⟩, by omega⟩)
      (fun k hk => by rw [mem_Icc] at hk; congr 1; omega)
  have hT_ub : ∑ k ∈ Icc 1 P'.card, T_sum (gProd g) (2 * k) D P' ≤
      sieveV (gProd g) P' *
        ((∑' k : ℕ, fHat (2 * (k + 1)) s) + ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) := by
    have h1 : ∑ k ∈ Icc 1 P'.card, T_sum (gProd g) (2 * k) D P' ≤
        sieveV (gProd g) P' * (∑ k ∈ Icc 1 P'.card, fHat (2 * k) s +
          ∑ k ∈ Icc 1 P'.card, E_bjs (1 + ε) (2 * k) s) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun k hk => T_sum_le_fHat_add_E_bjs (by have := (mem_Icc.mp hk).1; omega)
        hz (by simp [hDz]) hP'_bd hg_prod (by linarith) (allLevelsMertensCond_gProd_sd hP'_pr hCond)
    have hf_sum : ∑ k ∈ Icc 1 P'.card, fHat (2 * k) s ≤ ∑' k : ℕ, fHat (2 * (k + 1)) s := by
      rw [hIcc_eq (fun m => fHat m s)]; exact (fHat_even_summable hs_ge1).sum_le_tsum _ (fun _ _ => fHat_nonneg _ _)
    have hE_sum : ∑ k ∈ Icc 1 P'.card, E_bjs (1 + ε) (2 * k) s ≤
        ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
      rw [hIcc_eq (fun m => E_bjs (1 + ε) m s)]
      have hτ := (tauBJS_even_summable hε0 hε validDecaySeq_const).sum_le_tsum (range P'.card)
        (fun _ _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _)
      calc ∑ k ∈ range P'.card, E_bjs (1 + ε) (2 * (k + 1)) s
          ≤ ∑ k ∈ range P'.card, ε * tauBJS constDecaySeq ε (2 * (k + 1)) * Real.exp 2 * h_bjs s :=
            sum_le_sum fun _ _ => E_bjs_le_tauBJS hε0 hε validDecaySeq_const _ s (by omega) hs_ge1
        _ = ε * (∑ k ∈ range P'.card, tauBJS constDecaySeq ε (2 * (k + 1))) * Real.exp 2 * h_bjs s := by
            rw [← sum_mul, ← sum_mul, ← mul_sum]
        _ ≤ ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hτ hε0.le) (Real.exp_pos 2).le) (h_bjs_nonneg s)
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (sieveV_nonneg fun p hp => (hg_prod p hp).2))
  have hf_eq : 1 - ∑' k : ℕ, fHat (2 * (k + 1)) s = buchstabf cBuchstab s := by
    rw [(External.buchstabSeriesPremise_proved.2 s hs_ge2).tsum_eq]; ring
  have hrem := (abs_le.mp (sum_ri_rem_abs_le I Q P' a (gProd g) X (DMinus D))).1
  have hbr : eulerProd g P' * (buchstabf cBuchstab s - ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) ≤
      sieveV (gProd g) P' - ∑ k ∈ Icc 1 P'.card, T_sum (gProd g) (2 * k) D P' := by
    rw [← hf_eq, ← sieveV_gProd_eq_sd hP'_pr g]; linarith
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr hQ_V) hX
  rw [eulerProd_union_disjoint g Q P' hdisj]; rw [sieveV_gProd_eq_sd hQ_pr g] at hsplit; linarith

/-! ### 4. Combinatorial Weight Expansion and Iterated Marked Sieve Count -/

private lemma cutR_le_of_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 9) : cutR a ≤ cutR b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (cutR_lt_succ (by omega)).le

private lemma find?_range_eq_some {n i : ℕ} {f : ℕ → Bool}
    (hi : i < n) (hfi : f i = true) (hprev : ∀ j < i, f j = false) :
    (List.range n).find? f = some i := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.find?_append]
    by_cases him : i < m
    · rw [ih him]; rfl
    · have : i = m := by omega
      subst this
      have hnone : (List.range i).find? f = none :=
        List.find?_eq_none.mpr fun j hj => by simp [hprev j (List.mem_range.mp hj)]
      simp [hnone, hfi]

private lemma binOf_eq_iff {N p i : ℕ} (hN : 2 ≤ N) (hi : i < 9) :
    binOf N p = i ↔ (N : ℝ) ^ cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (i + 1) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  unfold binOf
  constructor
  · intro hbin
    cases hfind : (List.range 9).find? (fun j =>
        decide ((N : ℝ) ^ cutR j ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (j + 1))) with
    | none => rw [hfind] at hbin; simp at hbin; omega
    | some j =>
      rw [hfind] at hbin; simp at hbin; subst hbin
      have hdec := List.find?_some hfind
      exact of_decide_eq_true hdec
  · intro hp
    have hfind : (List.range 9).find? (fun j =>
        decide ((N : ℝ) ^ cutR j ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (j + 1))) = some i :=
      find?_range_eq_some hi (decide_eq_true hp) fun j hj => decide_eq_false fun hjp => by
        have hpow := Real.rpow_le_rpow_of_exponent_le hN1.le (cutR_le_of_le (a := j + 1) (b := i) (by omega) (by omega))
        linarith [hp.1, hjp.2]
    rw [hfind]; rfl

private lemma list_count_map_eq_filter_length {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → β) (b : β) :
    (l.map f).count b = (l.filter (fun x => decide (f x = b))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons, ih]
    by_cases h : f a = b
    · simp [h]
    · simp [h, beq_false_of_ne h]

private lemma count_occVec_eq_card_filter (N m i : ℕ) :
    (occVec N m).count i = (m.primeFactors.filter (fun p => binOf N p = i)).card := by
  unfold occVec
  rw [(List.mergeSort_perm _ _).count_eq, list_count_map_eq_filter_length,
    ← List.toFinset_card_of_nodup ((nodup_toList m.primeFactors).filter _)]
  congr 1; ext p; simp

private lemma mem_roughCand_t1_iff_sifted {N d a m : ℕ}
    (hEven : Even N) (hN : 4 ≤ N) (hdN : d ≤ N) (ha : a < d) (hcop2 : Nat.Coprime (N - a) d) :
    (m ∈ roughCand N d a ∧ ¬ (occVec N m).contains 0) ↔
      (m ∈ shiftedCand N d a ∧ ∀ q ∈ siftPrimes N d ((N : ℝ) ^ cutR 1), ¬ q ∣ m) := by
  have hN2 : 2 ≤ N := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  constructor
  · rintro ⟨hmR, hno0⟩
    rcases mem_filter.mp hmR with ⟨hmsh, hrough⟩
    have hc0 : (occVec N m).count 0 = 0 := List.count_eq_zero.mpr fun h => hno0 (List.contains_iff_mem.mpr h)
    rw [count_occVec_eq_card_filter, card_eq_zero, filter_eq_empty_iff] at hc0
    refine ⟨hmsh, fun q hq hqm => ?_⟩
    rcases mem_filter.mp hq with ⟨hqlt, hqP, _, _⟩
    have hqpf : q ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqP, hqm, by have := (shiftedCand_mem_bounds hN hmsh).1; omega⟩
    exact hc0 hqpf ((binOf_eq_iff hN2 (by decide : 0 < 9)).mpr
      ⟨by rw [cutR_zero]; exact hrough q hqpf, Nat.lt_ceil.mp (mem_range.mp hqlt)⟩)
  · rintro ⟨hmsh, hsift⟩
    have hrough1 : ∀ q ∈ m.primeFactors, (N : ℝ) ^ cutR 1 ≤ (q : ℝ) := by
      intro q hq
      rcases Nat.mem_primeFactors.mp hq with ⟨hqP, hqm, _⟩
      have hcop := shiftedCand_coprime_mul hN hdN ha hcop2 hmsh
      have hqndvd : ¬ q ∣ N * d := fun hdvd => by
        have hg := Nat.dvd_gcd hqm hdvd; rw [hcop.gcd_eq_one] at hg; exact hqP.not_dvd_one hg
      have hqgt2 : 2 < q := by
        have := hqP.two_le
        have : q ≠ 2 := fun h2 => hqndvd (h2 ▸ dvd_mul_of_dvd_left (even_iff_two_dvd.mp hEven) d)
        omega
      by_contra hlt; push Not at hlt
      exact hsift q (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hlt), hqP, hqgt2, hqndvd⟩) hqm
    have hpow01 : (N : ℝ) ^ t0 ≤ (N : ℝ) ^ cutR 1 := by
      rw [← cutR_zero]; exact Real.rpow_le_rpow_of_exponent_le hN1.le (cutR_lt_succ (by decide)).le
    refine ⟨mem_filter.mpr ⟨hmsh, fun q hq => hpow01.trans (hrough1 q hq)⟩, fun hcont => ?_⟩
    have hpos : 0 < (occVec N m).count 0 := List.count_pos_iff.mpr (List.contains_iff_mem.mp hcont)
    rw [count_occVec_eq_card_filter, card_pos] at hpos
    rcases hpos with ⟨q, hq⟩
    rcases mem_filter.mp hq with ⟨hqpf, hbin0⟩
    linarith [((binOf_eq_iff hN2 (by decide : 0 < 9)).mp hbin0).2, hrough1 q hqpf]

private lemma foldl_mul_range9 (f : ℕ → ℕ) :
    (List.range 9).foldl (fun acc i => acc * f i) 1 = ∏ i ∈ range 9, f i := by
  have haux : ∀ n a, (List.range n).foldl (fun acc i => acc * f i) a = a * ∏ i ∈ range n, f i := by
    intro n; induction n with
    | zero => intro a; simp
    | succ k ih => intro a; rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        prod_range_succ, mul_assoc]
  simpa using haux 9 1

private lemma nat_mul_descFactorial_pred (n k : ℕ) :
    n * Nat.descFactorial (n - 1) k = Nat.descFactorial n (k + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, show m + 1 - (r + 1) = m - r by omega, ← ih]; ring

private noncomputable def markedTupleIndicator (N d : ℕ) : List ℕ → Finset ℕ → ℕ → ℕ
  | [], _, _ => 1
  | i :: rest, used, m =>
      ∑ p ∈ (primeBinCoprime N d (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used ∧ p ∣ m),
        markedTupleIndicator N d rest (insert p used) m

private lemma markedTupleIndicator_eq_prod_descFactorial {N d m : ℕ}
    (hN : 2 ≤ N) (hm0 : m ≠ 0) (hcop : Nat.Coprime m (N * d)) :
    ∀ (ids : List ℕ) (used : Finset ℕ), (∀ i ∈ ids, i < 9) →
      markedTupleIndicator N d ids used m =
        ∏ i ∈ range 9, Nat.descFactorial
          ((m.primeFactors.filter (fun p => binOf N p = i ∧ p ∉ used)).card) (ids.count i)
  | [], used, _ => by simp [markedTupleIndicator]
  | i₀ :: rest, used, hids => by
    have hi₀ : i₀ < 9 := hids i₀ List.mem_cons_self
    have hrest : ∀ i ∈ rest, i < 9 := fun i hi => hids i (List.mem_cons_of_mem i₀ hi)
    set S₀ := m.primeFactors.filter (fun p => binOf N p = i₀ ∧ p ∉ used)
    have hset : (primeBinCoprime N d (cutR i₀) (cutR (i₀ + 1))).filter (fun p => p ∉ used ∧ p ∣ m) = S₀ := by
      ext p
      simp only [S₀, primeBinCoprime, mem_filter, mem_primeBin_iff, Nat.mem_primeFactors, binOf_eq_iff hN hi₀]
      exact ⟨fun ⟨⟨⟨hpP, hlo, hhi⟩, _⟩, hpnu, hpm⟩ => ⟨⟨hpP, hpm, hm0⟩, ⟨hlo, hhi⟩, hpnu⟩,
        fun ⟨⟨hpP, hpm, _⟩, ⟨hlo, hhi⟩, hpnu⟩ => ⟨⟨⟨hpP, hlo, hhi⟩, fun hdvd => by
          have hg := Nat.dvd_gcd hpm hdvd; rw [hcop.gcd_eq_one] at hg; exact hpP.not_dvd_one hg⟩, hpnu, hpm⟩⟩
    simp only [markedTupleIndicator, hset]
    have hinner : ∀ p ∈ S₀, markedTupleIndicator N d rest (insert p used) m =
        Nat.descFactorial (S₀.card - 1) (rest.count i₀) *
          ∏ i ∈ (range 9).erase i₀, Nat.descFactorial
            ((m.primeFactors.filter (fun q => binOf N q = i ∧ q ∉ used)).card) (rest.count i) := by
      intro p hp
      rw [markedTupleIndicator_eq_prod_descFactorial hN hm0 hcop rest (insert p used) hrest,
        ← mul_prod_erase (range 9) _ (mem_range.mpr hi₀)]
      have hpi₀ : binOf N p = i₀ := (mem_filter.mp hp).2.1
      have hcard0 : (m.primeFactors.filter (fun q => binOf N q = i₀ ∧ q ∉ insert p used)).card = S₀.card - 1 := by
        rw [show m.primeFactors.filter (fun q => binOf N q = i₀ ∧ q ∉ insert p used) = S₀.erase p by
          ext q; simp only [S₀, mem_filter, mem_erase, mem_insert, not_or]; tauto, card_erase_of_mem hp]
      rw [hcard0]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have hine : i ≠ i₀ := (mem_erase.mp hi).1
      rw [show m.primeFactors.filter (fun q => binOf N q = i ∧ q ∉ insert p used) =
          m.primeFactors.filter (fun q => binOf N q = i ∧ q ∉ used) by
        ext q; simp only [mem_filter, mem_insert, not_or]
        exact ⟨fun ⟨a, b, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, fun h => hine (by rw [← b, h, hpi₀]), c⟩⟩]
    rw [sum_congr rfl hinner, sum_const, smul_eq_mul, ← mul_assoc, nat_mul_descFactorial_pred,
      ← mul_prod_erase (range 9) _ (mem_range.mpr hi₀), show (i₀ :: rest).count i₀ = rest.count i₀ + 1 by simp]
    congr 1
    refine prod_congr rfl fun i hi => by
      simp [List.count_cons, beq_false_of_ne (mem_erase.mp hi).1.symm]

private lemma markedTupleIndicator_empty_eq {N d m : ℕ}
    (hN : 2 ≤ N) (hm0 : m ≠ 0) (hcop : Nat.Coprime m (N * d)) {ids : List ℕ} (hids : ∀ i ∈ ids, i < 9) :
    markedTupleIndicator N d ids ∅ m = markWaysList (occVec N m) ids * occFact ids := by
  rw [markedTupleIndicator_eq_prod_descFactorial hN hm0 hcop ids ∅ hids]
  unfold markWaysList occFact
  rw [foldl_mul_range9, foldl_mul_range9, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [show m.primeFactors.filter (fun p => binOf N p = i ∧ p ∉ (∅ : Finset ℕ)) =
      m.primeFactors.filter (fun p => binOf N p = i) by ext p; simp,
    ← count_occVec_eq_card_filter, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

noncomputable def iterSieveCount (N d a : ℕ) (z : ℝ) : List ℕ → Finset ℕ → ℕ → ℝ
  | [], _, e => sieveCount ((shiftedCand N d a).filter (fun m => e ∣ m)) (fun _ => (1 : ℝ)) (siftPrimes N d z)
  | i :: rest, used, e =>
      ∑ p ∈ (primeBinCoprime N d (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used),
        iterSieveCount N d a z rest (insert p used) (e * p)

private lemma sum_markedTupleIndicator_eq_iterSieveCount {N d a : ℕ}
    (hEven : Even N) (hN : 4 ≤ N) (hdN : d ≤ N) (ha : a < d) (hcop2 : Nat.Coprime (N - a) d) :
    ∀ (ids : List ℕ) (used : Finset ℕ) (e : ℕ), e ≠ 0 → e.primeFactors = used →
      ∑ m ∈ (roughCand N d a).filter (fun m => e ∣ m), (markedTupleIndicator N d ids used m : ℝ) =
        iterSieveCount N d a ((N : ℝ) ^ t0) ids used e
  | [], used, e, _, _ => by
    simp only [markedTupleIndicator, iterSieveCount, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one,
      sieveCount_const_one]
    congr 2; ext m; simp only [mem_filter, mem_roughCand_iff_sifted hEven hN hdN ha hcop2]; tauto
  | i :: rest, used, e, he0, hepf => by
    simp only [markedTupleIndicator, iterSieveCount, Nat.cast_sum]
    set B := (primeBinCoprime N d (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used)
    have hinner : ∀ m ∈ (roughCand N d a).filter (fun m => e ∣ m),
        (∑ p ∈ (primeBinCoprime N d (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used ∧ p ∣ m),
          (markedTupleIndicator N d rest (insert p used) m : ℝ)) =
        ∑ p ∈ B, if p ∣ m then (markedTupleIndicator N d rest (insert p used) m : ℝ) else 0 := fun m _ => by
      rw [← sum_filter]; refine sum_congr (by ext p; simp only [B, mem_filter]; tauto) fun _ _ => rfl
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hpP : p.Prime := (mem_primeBin_iff.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have hcop_ep : Nat.Coprime e p :=
      (hpP.coprime_iff_not_dvd.mpr fun hpe =>
        (mem_filter.mp hp).2 (hepf ▸ Nat.mem_primeFactors.mpr ⟨hpP, hpe, he0⟩)).symm
    have hfilt : ((roughCand N d a).filter (fun m => e ∣ m)).filter (fun m => p ∣ m) =
        (roughCand N d a).filter (fun m => (e * p) ∣ m) := by
      ext m; simp only [mem_filter]
      exact ⟨fun ⟨⟨hm, hem⟩, hpm⟩ => ⟨hm, hcop_ep.mul_dvd_of_dvd_of_dvd hem hpm⟩,
        fun ⟨hm, h⟩ => ⟨⟨hm, dvd_trans (dvd_mul_right e p) h⟩, dvd_trans (dvd_mul_left p e) h⟩⟩
    rw [← sum_filter, hfilt]
    exact sum_markedTupleIndicator_eq_iterSieveCount hEven hN hdN ha hcop2 rest (insert p used) (e * p)
      (Nat.mul_ne_zero he0 hpP.ne_zero)
      (by rw [Nat.primeFactors_mul he0 hpP.ne_zero, hepf, hpP.primeFactors, union_comm, insert_eq])

/-- Decidable check for all 35 rows of `ChenCore.weightTable`. -/
def validDirectRowBool (row : List ℕ × ℕ × ℤ) : Bool :=
  let ids := row.1; let q := row.2.1; let w := row.2.2
  (q == 0 || (ids == [] && q == 1)) && (ids.length ≤ 3) && (ids.all (fun i => i < 8)) &&
  (w != 0) && (Int.natAbs w ≤ 1000) &&
  (5 * (cutsNat.getD q 1000 + 10 + (ids.map (fun i => cutsNat.getD (i + 1) 1000)).sum) < 2333)

lemma weightTable_all_valid : weightTable.all validDirectRowBool = true := by decide

lemma validDirectRow_props {row : List ℕ × ℕ × ℤ} (h : validDirectRowBool row = true) :
    (row.2.1 = 0 ∨ (row.1 = [] ∧ row.2.1 = 1)) ∧ row.1.length ≤ 3 ∧ (∀ i ∈ row.1, i < 8) ∧
    row.2.2 ≠ 0 ∧ |(row.2.2 : ℝ)| ≤ 1000 ∧
    cutR row.2.1 + 1 / 100 < θ - (row.1.map (fun i => cutR (i + 1))).sum := by
  unfold validDirectRowBool at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hq, hlen⟩, hall⟩, hne0⟩, hw1000⟩, hsum_nat⟩
  refine ⟨hq, hlen, hall, hne0, ?_, ?_⟩
  · have h1 : -1000 ≤ row.2.2 ∧ row.2.2 ≤ 1000 := by omega
    rw [abs_le]; exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  · have hsum_map : (row.1.map (fun i => cutR (i + 1))).sum =
        ((row.1.map (fun i => cutsNat.getD (i + 1) 1000)).sum : ℝ) / 1000 := by
      clear hq hlen hall hne0 hw1000 hsum_nat
      induction row.1 with
      | nil => simp
      | cons i rest ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]; unfold cutR cutRat; push_cast; ring
    have hnatR : (5 : ℝ) * (((cutsNat.getD row.2.1 1000 : ℝ) + 10 +
        ((row.1.map (fun i => cutsNat.getD (i + 1) 1000)).sum : ℝ))) < 2333 := by exact_mod_cast hsum_nat
    rw [hsum_map]; unfold cutR cutRat θ
    have hcR : (((cutsNat.getD row.2.1 1000 : ℚ) / 1000 : ℚ) : ℝ) = (cutsNat.getD row.2.1 1000 : ℝ) / 1000 := by
      push_cast; rfl
    rw [hcR]; linarith

private lemma foldl_add_eq_map_sum {α : Type*} (l : List α) (f : α → ℤ) :
    ∀ a : ℤ, l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l with
  | nil => intro a; simp
  | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

lemma sum_weightW_roughCand_eq_table_sum {N d a : ℕ}
    (hEven : Even N) (hN : 4 ≤ N) (hdN : d ≤ N) (ha : a < d) (hcop2 : Nat.Coprime (N - a) d) :
    ∑ m ∈ roughCand N d a, weightW (occVec N m) =
      (weightTable.map (fun row => ((row.2.2 : ℝ) / (1000 * (occFact row.1 : ℝ))) *
        iterSieveCount N d a ((N : ℝ) ^ cutR row.2.1) row.1 ∅ 1)).sum := by
  let rowVal : (List ℕ × ℕ × ℤ) → ℕ → ℝ := fun row m =>
    if row.1 == [] && row.2.1 == 1 && (occVec N m).contains 0 then 0 else (markWaysList (occVec N m) row.1 : ℝ)
  have hrow_pt : ∀ m : ℕ, weightW (occVec N m) =
      (weightTable.map (fun row => ((row.2.2 : ℝ) / 1000) * rowVal row m)).sum := fun m => by
    unfold weightW weightMilli
    rw [foldl_add_eq_map_sum weightTable _ 0, zero_add]
    have hcast : ∀ l : List (List ℕ × ℕ × ℤ),
        (((l.map (fun row => if row.1 == [] && row.2.1 == 1 && (occVec N m).contains 0 then (0 : ℤ)
            else row.2.2 * (markWaysList (occVec N m) row.1 : ℤ))).sum : ℤ) : ℝ) / 1000 =
        (l.map (fun row => ((row.2.2 : ℝ) / 1000) * rowVal row m)).sum := fun l => by
      induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih, rowVal]
        congr 1; split_ifs <;> push_cast <;> ring
    exact hcast weightTable
  simp_rw [hrow_pt]
  have hswap : ∀ l : List (List ℕ × ℕ × ℤ),
      ∑ m ∈ roughCand N d a, (l.map (fun row => ((row.2.2 : ℝ) / 1000) * rowVal row m)).sum =
      (l.map (fun row => ((row.2.2 : ℝ) / 1000) * ∑ m ∈ roughCand N d a, rowVal row m)).sum := fun l => by
    induction l with
    | nil => simp
    | cons r rs ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, ← mul_sum]
  rw [hswap]
  refine congrArg List.sum (List.map_congr_left fun row hrow => ?_)
  obtain ⟨hq, _, hall8, _, _, _⟩ := validDirectRow_props (List.all_eq_true.mp weightTable_all_valid row hrow)
  have hof_pos : (0 : ℝ) < (occFact row.1 : ℝ) := by exact_mod_cast occFact_pos row.1
  rcases hq with hq0 | ⟨hids_nil, hq1⟩
  · have hraw : ∑ m ∈ roughCand N d a, rowVal row m =
        iterSieveCount N d a ((N : ℝ) ^ cutR row.2.1) row.1 ∅ 1 / (occFact row.1 : ℝ) := by
      rw [eq_div_iff hof_pos.ne', sum_mul, hq0, cutR_zero,
        ← sum_markedTupleIndicator_eq_iterSieveCount hEven hN hdN ha hcop2 row.1 ∅ 1 one_ne_zero (by simp),
        show (roughCand N d a).filter (fun m => 1 ∣ m) = roughCand N d a by ext m; simp]
      refine sum_congr rfl fun m hm => ?_
      have hv : rowVal row m = (markWaysList (occVec N m) row.1 : ℝ) := by
        dsimp [rowVal]; simp [hq0]
      rw [hv]
      have hmsh := (mem_filter.mp hm).1
      exact_mod_cast (markedTupleIndicator_empty_eq (by omega)
        (by have := (shiftedCand_mem_bounds hN hmsh).1; omega)
        (shiftedCand_coprime_mul hN hdN ha hcop2 hmsh)
        (fun i hi => by have := hall8 i hi; omega)).symm
    rw [hraw]; ring
  · rcases row with ⟨ids, q, w⟩
    dsimp only at hids_nil hq1 ⊢; subst hids_nil; subst hq1
    have hof1 : occFact [] = 1 := by decide
    have hmw1 : ∀ v, markWaysList v [] = 1 := fun v => by unfold markWaysList; rw [foldl_mul_range9]; simp
    rw [hof1, Nat.cast_one, mul_one]; congr 1
    simp only [rowVal, beq_self_eq_true, Bool.true_and, hmw1, Nat.cast_one, iterSieveCount, sieveCount_const_one]
    rw [show (shiftedCand N d a).filter (fun m => 1 ∣ m) = shiftedCand N d a by ext m; simp]
    have hrew : ∑ m ∈ roughCand N d a, (if (occVec N m).contains 0 = true then (0 : ℝ) else 1) =
        (((roughCand N d a).filter (fun m => ¬ (occVec N m).contains 0)).card : ℝ) := by
      rw [show (((roughCand N d a).filter (fun m => ¬ (occVec N m).contains 0)).card : ℝ) =
          ∑ _m ∈ (roughCand N d a).filter (fun m => ¬ (occVec N m).contains 0), (1 : ℝ) by simp, sum_filter]
      exact sum_congr rfl fun m _ => by cases (occVec N m).contains 0 <;> simp
    rw [hrew]; congr 2; ext m
    simp only [mem_filter, mem_roughCand_t1_iff_sifted hEven hN hdN ha hcop2]

end SieveDirect
