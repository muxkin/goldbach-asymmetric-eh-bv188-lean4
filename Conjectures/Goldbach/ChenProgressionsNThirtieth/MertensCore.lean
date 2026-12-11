import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.MertensTwoVar

/-!
# Mertens First, Second, and Third Theorems

Core analytic Mertens estimates for `ChenProgressionsNThirtieth`:
1. `mertens_first`: `|∑_{p ≤ x} log p / p - log x| ≤ C₁` for `x ≥ 1`.
2. `mertens_reciprocal_sum`: `∑_{p ≤ x} 1/p = log (log x) + M + O(1 / log x)` for `x ≥ 2`.
3. `mertens_third_asymptotic`: `(log z) * ∏_{p < z} (1 - 1/p) → exp (-γ)` as `z → ∞`.
-/

namespace ChenMertens

open Filter MeasureTheory Topology
open scoped BigOperators

/-! ### 1. Mertens First and Second Theorems -/

/-- Sum of `log p / p` over primes `p ≤ x`. -/
noncomputable def primeLogDivSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

/-- Sum of `1 / p` over primes `p ≤ x`. -/
noncomputable def primeRecipSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

/-- Sum of `1 / p` over primes `p < x`. -/
noncomputable def primeRecipSumLt (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

private lemma card_Icc_filter_dvd {n d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
  have hbij : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = (Finset.Icc 1 (n / d)).card := by
    refine (Finset.card_bij (fun m _ => d * m) ?_ ?_ ?_).symm
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmd⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d m⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · exact (Nat.mul_le_mul_left d hmd).trans (Nat.mul_div_le n d)
    · intro m₁ _ m₂ _ h
      exact mul_left_cancel₀ (by omega : d ≠ 0) h
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkI, m, rfl⟩
      rcases Finset.mem_Icc.mp hkI with ⟨h1, hle⟩
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp at h1
      have hmd : m ≤ n / d :=
        (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by simpa [mul_comm] using hle)
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmd⟩, rfl⟩
  rw [hbij, Nat.card_Icc]
  exact Nat.add_sub_cancel (n / d) 1

private lemma sum_log_Icc_eq_sum_vonMangoldt_mul_div (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
  calc ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)
      = ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (ArithmeticFunction.vonMangoldt_sum (n := k)).symm
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
          if d ∣ k then ArithmeticFunction.vonMangoldt d else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdk, hk0⟩
          have hd0 : d ≠ 0 := fun h0 => by subst h0; simp at hdk; exact hk0 hdk
          exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hd0, (Nat.le_of_dvd (by omega) hdk).trans hkn⟩, hdk⟩
        · rintro ⟨_, hdk⟩
          exact ⟨hdk, by omega⟩
    _ = ∑ d ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          if d ∣ k then ArithmeticFunction.vonMangoldt d else 0 := Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
          card_Icc_filter_dvd (Finset.mem_Icc.mp hd).1]

private lemma integral_log_one_to_nat {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (1 : ℝ)..(n : ℝ), Real.log t = (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (n : ℝ),
      HasDerivAt (fun x : ℝ => x * Real.log x - x) (Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le h1n] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x - x) (1 * Real.log t + t * t⁻¹ - 1) t :=
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0)).sub (hasDerivAt_id' t)
    convert h1 using 1
    field_simp [ht0]
    ring
  have hint : IntervalIntegrable Real.log volume (1 : ℝ) (n : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h1n]
    exact Real.continuousOn_log.mono fun t ht => by show t ≠ 0; linarith [ht.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Real.log_one, mul_zero, zero_sub, sub_neg_eq_add] at hftc
  linarith

private lemma sum_log_Icc_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  constructor
  · rw [← integral_log_one_to_nat hn]
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hhi : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hi1 : IntervalIntegrable Real.log volume (1 : ℝ) (m : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hm1]
        exact Real.continuousOn_log.mono fun t ht => by show t ≠ 0; linarith [ht.1]
      have hi2 : IntervalIntegrable Real.log volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hhi]
        exact Real.continuousOn_log.mono fun t ht => by show t ≠ 0; linarith [ht.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hstep : ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
        calc ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t
            ≤ ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log ((m + 1 : ℕ) : ℝ) := by
              refine intervalIntegral.integral_mono_on hhi hi2 intervalIntegrable_const ?_
              intro t ht
              exact Real.log_le_log (by linarith [ht.1]) ht.2
          _ = (((m + 1 : ℕ) : ℝ) - (m : ℝ)) * Real.log ((m + 1 : ℕ) : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ = Real.log ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnot]
      linarith
  · calc ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log (n : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
          exact Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkn)
      _ = (n : ℝ) * Real.log (n : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : n + 1 - 1 = n := by omega
          rw [this]

private lemma sum_vonMangoldt_div_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 1 ≤ ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) ∧
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        Real.log (n : ℝ) + (Real.log 4 + 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have heq := sum_log_Icc_eq_sum_vonMangoldt_mul_div n
  have hlog := sum_log_Icc_bounds hn
  have hpsi_eq : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d = Chebyshev.psi (n : ℝ) := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hpsi_le : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d ≤
      (Real.log 4 + 4) * (n : ℝ) := by
    rw [hpsi_eq]
    exact Chebyshev.psi_le_const_mul_self hn_pos.le
  have hupper : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) ≤
      (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hdiv_le : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le n d)
    have h1 := mul_le_mul_of_nonneg_left hdiv_le (ArithmeticFunction.vonMangoldt_nonneg (n := d))
    calc ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ)
        ≤ ArithmeticFunction.vonMangoldt d * ((n : ℝ) / (d : ℝ)) := h1
      _ = (n : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by ring
  have hlower : (n : ℝ) * (∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d ≤
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hlt : n < d * (n / d + 1) := Nat.lt_mul_div_succ n (by omega)
    have hltR : (n : ℝ) < (d : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv_ge : (n : ℝ) / (d : ℝ) - 1 ≤ ((n / d : ℕ) : ℝ) := by
      have : (n : ℝ) / (d : ℝ) < ((n / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr (by linarith)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hdiv_ge (ArithmeticFunction.vonMangoldt_nonneg (n := d))
    calc (n : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) - ArithmeticFunction.vonMangoldt d
        = ArithmeticFunction.vonMangoldt d * ((n : ℝ) / (d : ℝ) - 1) := by ring
      _ ≤ ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := h1
  constructor
  · have hA : (n : ℝ) * (Real.log (n : ℝ) - 1) ≤
        (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hA hn_pos
  · have hB : (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        (n : ℝ) * (Real.log (n : ℝ) + (Real.log 4 + 4)) := by
      linarith
    exact le_of_mul_le_mul_left hB hn_pos

private lemma sum_Icc_two_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, r ^ k ≤ r ^ 2 / (1 - r) := by
  have h1mr : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1mr]
  have hmul : (∑ k ∈ Finset.Icc 2 K, r ^ k) * (1 - r) =
      ∑ k ∈ Finset.Icc 2 K, (r ^ k - r ^ (k + 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hmul]
  rcases lt_or_ge K 2 with hK | hK
  · have hemp : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have htele : ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ Finset.Icc 2 m, (r ^ k - r ^ (k + 1)) = r ^ 2 - r ^ (m + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have hIcc : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : j + 1 ∉ Finset.Icc 2 j := by simp
        rw [hIcc, Finset.sum_insert hnot, ih]
        ring
    rw [htele K hK]
    have hnn : 0 ≤ r ^ (K + 1) := pow_nonneg hr0 _
    linarith

private noncomputable def ppTailConst : ℝ :=
  4 * ∑' m : ℕ, (m : ℝ) ^ (-(3 / 2 : ℝ))

private lemma primePower_tail_bound (n : ℕ) :
    0 ≤ (∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
          primeLogDivSum (n : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
          primeLogDivSum (n : ℝ) ≤ ppTailConst := by
  have hprime_sum : primeLogDivSum (n : ℝ) =
      ∑ d ∈ (Finset.Icc 1 n).filter Nat.Prime, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    unfold primeLogDivSum
    rw [Nat.floor_natCast]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hp1, hp2⟩; exact ⟨⟨hp2.one_le, by omega⟩, hp2⟩
      · rintro ⟨⟨_, hp1⟩, hp2⟩; exact ⟨by omega, hp2⟩
    · rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hdiff_eq : (∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      primeLogDivSum (n : ℝ) =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    rw [hprime_sum]
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Nat.Prime
      (fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ))
    linarith
  constructor
  · rw [hdiff_eq]
    exact Finset.sum_nonneg fun d _ =>
      div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := d)) (Nat.cast_nonneg d)
  · rcases lt_or_ge n 2 with hn2 | hn2
    · have hemp : (Finset.Icc 1 n).filter (fun d => ¬ d.Prime) ⊆ {1} := by
        intro d hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd; simp; omega
      have hzero : ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime),
          ArithmeticFunction.vonMangoldt d / (d : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd1 : d = 1 := Finset.mem_singleton.mp (hemp hd)
        subst hd1
        simp
      rw [hdiff_eq, hzero]
      unfold ppTailConst
      exact mul_nonneg (by norm_num) (tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _)
    · have hIoc : Finset.Icc 1 n = Finset.Ioc 0 ⌊(n : ℝ)⌋₊ := by
        rw [Nat.floor_natCast]; ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      have htot : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) =
          ∑ d ∈ (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter IsPrimePow,
            ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
        rw [hIoc, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hp : IsPrimePow d
        · simp [hp]
        · simp [hp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
      rw [htot, Chebyshev.sum_PrimePow_eq_sum_sum
        (fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ)) (Nat.cast_nonneg n)]
      set K : ℕ := ⌊Real.log (n : ℝ) / Real.log 2⌋₊
      have hK1 : 1 ≤ K := by
        refine Nat.le_floor ?_
        have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        push_cast
        rw [one_le_div (Real.log_pos one_lt_two)]
        exact Real.log_le_log (by norm_num) hn2R
      have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1not : 1 ∉ Finset.Icc 2 K := by simp
      rw [hsplit, Finset.sum_insert h1not]
      have hk1 : ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / (1 : ℕ))⌋₊).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt (p ^ 1) / ((p ^ 1 : ℕ) : ℝ) = primeLogDivSum (n : ℝ) := by
        simp only [Nat.cast_one, div_one, Real.rpow_one, pow_one, Nat.floor_natCast]
        rw [hprime_sum]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
        exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp⟩,
          fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp⟩⟩
      rw [hk1, add_sub_cancel_left]
      have hstep1 : ∑ k ∈ Finset.Icc 2 K,
          ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
            ArithmeticFunction.vonMangoldt (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.Icc 2 K,
            ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) * ((1 / (p : ℝ)) ^ k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hsub : (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime ⊆
            (Finset.Icc 1 n).filter Nat.Prime := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpI, hpp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, ?_⟩, hpp⟩
          have hple : p ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ := (Finset.mem_Ioc.mp hpI).2
          have h1 : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 := by
              rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]; exact_mod_cast (by omega : 1 ≤ k)
            calc (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hn1 hexp
              _ = (n : ℝ) := Real.rpow_one _
          have hfl : ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ≤ n := by
            have hfm : ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ≤ ⌊(n : ℝ)⌋₊ := Nat.floor_mono h1
            rwa [Nat.floor_natCast] at hfm
          exact hple.trans hfl
        calc ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
              ArithmeticFunction.vonMangoldt (p ^ k) / ((p ^ k : ℕ) : ℝ)
            = ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
              Real.log (p : ℝ) * ((1 / (p : ℝ)) ^ k) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpp : p.Prime := (Finset.mem_filter.mp hp).2
              rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
                ArithmeticFunction.vonMangoldt_apply_prime hpp]
              push_cast
              rw [one_div, inv_pow, div_eq_mul_inv]
          _ ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              Real.log (p : ℝ) * ((1 / (p : ℝ)) ^ k) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
                mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
                  (by positivity)
      refine hstep1.trans ?_
      rw [Finset.sum_comm]
      have hstep2 : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 2 K, Real.log (p : ℝ) * ((1 / (p : ℝ)) ^ k) ≤
          ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        rw [← Finset.mul_sum]
        have hgeom : ∑ k ∈ Finset.Icc 2 K, (1 / (p : ℝ)) ^ k ≤
            (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) :=
          sum_Icc_two_geom_le (by positivity) (by rw [div_lt_one hp_pos]; linarith) K
        have hsimp : (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp
        have hlog_le : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
          have hsq : (p : ℝ) = (Real.sqrt (p : ℝ)) ^ 2 := (Real.sq_sqrt hp_pos.le).symm
          have h1 : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
            conv_lhs => rw [hsq]
            rw [Real.log_pow]
            ring
          have h2 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) := by
            have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
            linarith
          linarith
        have hmul1 : Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 K, (1 / (p : ℝ)) ^ k ≤
            (2 * Real.sqrt (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          exact mul_le_mul hlog_le (hgeom.trans_eq hsimp) (by positivity) (by positivity)
        refine hmul1.trans ?_
        have hp1_ge : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
        have hden : (p : ℝ) * ((p : ℝ) / 2) ≤ (p : ℝ) * ((p : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hp1_ge hp_pos.le
        have hfrac : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / (p : ℝ) ^ 2 := by
          have h1 : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) * ((p : ℝ) / 2)) :=
            one_div_le_one_div_of_le (by positivity) hden
          have h2 : 1 / ((p : ℝ) * ((p : ℝ) / 2)) = 2 / (p : ℝ) ^ 2 := by
            field_simp [hp_pos.ne']
          linarith
        have h3 : (2 * Real.sqrt (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
            (2 * Real.sqrt (p : ℝ)) * (2 / (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        refine h3.trans_eq ?_
        rw [Real.sqrt_eq_rpow, show (p : ℝ) ^ (2 : ℕ) = (p : ℝ) ^ (2 : ℝ) by norm_cast]
        rw [show (2 * (p : ℝ) ^ (1 / 2 : ℝ)) * (2 / (p : ℝ) ^ (2 : ℝ)) =
          4 * ((p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ (2 : ℝ)) by ring]
        rw [← Real.rpow_sub hp_pos]
        norm_num
      refine hstep2.trans ?_
      rw [← Finset.mul_sum]
      unfold ppTailConst
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hsumm : Summable (fun m : ℕ => (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
        Real.summable_nat_rpow.mpr (by norm_num)
      exact hsumm.sum_le_tsum _ fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _

private noncomputable def mertensFirstConst : ℝ := Real.log 4 + 5 + ppTailConst

private lemma mertensFirstConst_pos : 0 < mertensFirstConst := by
  unfold mertensFirstConst ppTailConst
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hts : 0 ≤ ∑' m : ℕ, (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
    tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _
  linarith

/-- Mertens first theorem: `|∑_{p ≤ x} log p / p - log x| ≤ C₁` for all `x ≥ 1`. -/
theorem mertens_first {x : ℝ} (hx : 1 ≤ x) :
    |primeLogDivSum x - Real.log x| ≤ mertensFirstConst := by
  set n : ℕ := Nat.floor x
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsum_eq : primeLogDivSum x = primeLogDivSum (n : ℝ) := by
    unfold primeLogDivSum
    rw [Nat.floor_natCast]
  rw [hsum_eq]
  rcases sum_vonMangoldt_div_bounds hn1 with ⟨hvm1, hvm2⟩
  rcases primePower_tail_bound n with ⟨hpp1, hpp2⟩
  have hlog_ge : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hn_le
  have hlog_diff : Real.log x - Real.log (n : ℝ) ≤ 1 := by
    rw [← Real.log_div (by linarith) hn_pos.ne']
    have hdiv : x / (n : ℝ) ≤ 1 + 1 / (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have : (1 + 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) + 1 := by field_simp [hn_pos.ne']
      linarith
    have h1 : Real.log (x / (n : ℝ)) ≤ x / (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) hn_pos)
    have h2 : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast hn1
    linarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpp_nn : 0 ≤ ppTailConst := by
    unfold ppTailConst
    exact mul_nonneg (by norm_num) (tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _)
  rw [abs_le]
  unfold mertensFirstConst
  constructor <;> linarith

private lemma integrableOn_Ioi_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Set.Ioi a) := by
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hd := ((Real.hasDerivAt_log ht0).inv hlog0).neg
    convert hd using 1
    field_simp [ht0, hlog0]
  have hnn : ∀ t ∈ Set.Ioi a, 0 ≤ (t * (Real.log t) ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    positivity
  have hlim : Tendsto (fun u : ℝ => -(Real.log u)⁻¹) atTop (𝓝 0) := by
    simpa using (Real.tendsto_log_atTop.inv_tendsto_atTop).neg
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim

private lemma integral_Ioi_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    ∫ t in Set.Ioi a, (t * (Real.log t) ^ 2)⁻¹ = (Real.log a)⁻¹ := by
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hd := ((Real.hasDerivAt_log ht0).inv hlog0).neg
    convert hd using 1
    field_simp [ht0, hlog0]
  have hnn : ∀ t ∈ Set.Ioi a, 0 ≤ (t * (Real.log t) ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    positivity
  have hlim : Tendsto (fun u : ℝ => -(Real.log u)⁻¹) atTop (𝓝 0) := by
    simpa using (Real.tendsto_log_atTop.inv_tendsto_atTop).neg
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim

private lemma measurable_primeLogDivSum : Measurable primeLogDivSum := by
  have hfn : Measurable (fun n : ℕ =>
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) :=
    measurable_of_countable _
  exact hfn.comp Nat.measurable_floor

private lemma measurable_primeRecipSum : Measurable primeRecipSum := by
  have hfn : Measurable (fun n : ℕ =>
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) :=
    measurable_of_countable _
  exact hfn.comp Nat.measurable_floor

private lemma integrableOn_mertensFirstRem {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2))
      (Set.Ioi a) := by
  have hdom := (integrableOn_Ioi_inv_mul_log_sq (by linarith : 1 < a)).const_mul mertensFirstConst
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) :=
      (measurable_primeLogDivSum.sub Real.measurable_log).div
        (measurable_id.mul (Real.measurable_log.pow_const 2))
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := by linarith [Set.mem_Ioi.mp ht]
    have ht0 : 0 < t := by linarith
    have hden_pos : 0 < t * (Real.log t) ^ 2 :=
      mul_pos ht0 (sq_pos_of_pos (Real.log_pos (by linarith [Set.mem_Ioi.mp ht])))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mertens_first ht1) (inv_nonneg.mpr hden_pos.le)

/-- Explicit Meissel-Mertens constant via Abel summation of `primeLogDivSum`. -/
noncomputable def mertensM : ℝ :=
  1 - Real.log (Real.log 2) +
    ∫ t in Set.Ioi (2 : ℝ), (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)

/-- Explicit Mertens second theorem error constant. -/
noncomputable def mertensC : ℝ := 2 * mertensFirstConst

lemma mertensC_pos : 0 < mertensC := by
  unfold mertensC
  linarith [mertensFirstConst_pos]

private lemma primeRecipSum_abel {x : ℝ} (_hx : 2 ≤ x) :
    primeRecipSum x =
      primeLogDivSum x / Real.log x +
        ∫ t in Set.Ioc (2 : ℝ) x, primeLogDivSum t / (t * (Real.log t) ^ 2) := by
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = primeLogDivSum t := by
    intro t
    unfold primeLogDivSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => rfl
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k = primeRecipSum x := by
    unfold primeRecipSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => ?_
    · ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    · dsimp only [c]
      split_ifs with hp
      · have hlog0 : Real.log (k : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
        field_simp [hlog0]
      · simp
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ => (Real.log u)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (Real.differentiableAt_log ht0).inv hlog0
  have hderiv_eq : ∀ t ∈ Set.Icc (2 : ℝ) x,
      deriv (fun u : ℝ => (Real.log u)⁻¹) t = -(t * (Real.log t) ^ 2)⁻¹ := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hd : HasDerivAt (fun u : ℝ => (Real.log u)⁻¹) (-t⁻¹ / (Real.log t) ^ 2) t :=
      (Real.hasDerivAt_log ht0).inv hlog0
    rw [hd.deriv]
    field_simp [ht0, hlog0]
  have hint : IntegrableOn (deriv (fun u : ℝ => (Real.log u)⁻¹)) (Set.Icc (2 : ℝ) x) := by
    have hcont : ContinuousOn (fun t : ℝ => -(t * (Real.log t) ^ 2)⁻¹) (Set.Icc (2 : ℝ) x) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hden0 : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
      exact ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀ hden0).neg.continuousWithinAt
    refine MeasureTheory.IntegrableOn.congr_fun hcont.integrableOn_Icc
      (fun t ht => (hderiv_eq t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x hdiff hint
  rw [hlhs, hsum_c x] at habel
  have hint_eq : ∫ t in Set.Ioc (2 : ℝ) x,
      deriv (fun u : ℝ => (Real.log u)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc (2 : ℝ) x, primeLogDivSum t / (t * (Real.log t) ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hderiv_eq t ⟨ht.1.le, ht.2⟩, hsum_c t]
    ring
  rw [hint_eq] at habel
  rw [div_eq_mul_inv, mul_comm (primeLogDivSum x)]
  linarith

/-- Explicit Mertens second theorem for `primeRecipSum x` (`∑_{p ≤ x} 1/p`). -/
theorem mertens_reciprocal_sum_explicit {x : ℝ} (hx : 2 ≤ x) :
    |primeRecipSum x - (Real.log (Real.log x) + mertensM)| ≤ mertensC / Real.log x := by
  have habel := primeRecipSum_abel hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_int : ∫ t in Set.Ioc (2 : ℝ) x, Real.log t / (t * (Real.log t) ^ 2) =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun u : ℝ => Real.log (Real.log u)) (Real.log t / (t * (Real.log t) ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hd : HasDerivAt (fun u : ℝ => Real.log (Real.log u)) ((Real.log t)⁻¹ * t⁻¹) t :=
        (Real.hasDerivAt_log hlogt).comp t (Real.hasDerivAt_log ht0)
      convert hd using 1
      field_simp [ht0, hlogt]
    have hint : IntervalIntegrable (fun t : ℝ => Real.log t / (t * (Real.log t) ^ 2)) volume 2 x := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx]
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hden0 : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlogt)
      exact ((Real.continuousAt_log ht0).div
        (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) hden0).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_rem_2 : IntegrableOn
      (fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) (Set.Ioi 2) :=
    integrableOn_mertensFirstRem le_rfl
  have hint_rem_ioc : IntegrableOn
      (fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) (Set.Ioc 2 x) :=
    hint_rem_2.mono_set Set.Ioc_subset_Ioi_self
  have hint_rem_x : IntegrableOn
      (fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) (Set.Ioi x) :=
    integrableOn_mertensFirstRem hx
  have hint_log_ioc : IntegrableOn
      (fun t : ℝ => Real.log t / (t * (Real.log t) ^ 2)) (Set.Ioc 2 x) := by
    have hcont : ContinuousOn (fun t : ℝ => Real.log t / (t * (Real.log t) ^ 2)) (Set.Icc 2 x) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hden0 : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlogt)
      exact ((Real.continuousAt_log ht0).div
        (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) hden0).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsplit_fun : ∫ t in Set.Ioc (2 : ℝ) x, primeLogDivSum t / (t * (Real.log t) ^ 2) =
      (∫ t in Set.Ioc (2 : ℝ) x, Real.log t / (t * (Real.log t) ^ 2)) +
      (∫ t in Set.Ioc (2 : ℝ) x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) := by
    rw [← MeasureTheory.integral_add hint_log_ioc hint_rem_ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    ring
  have hsplit_dom : ∫ t in Set.Ioi (2 : ℝ),
      (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2) =
      (∫ t in Set.Ioc (2 : ℝ) x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) +
      (∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) := by
    have hu : Set.Ioc (2 : ℝ) x ∪ Set.Ioi x = Set.Ioi 2 := Set.Ioc_union_Ioi_eq_Ioi hx
    rw [← hu]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_rem_ioc hint_rem_x
  have hdiff : primeRecipSum x - (Real.log (Real.log x) + mertensM) =
      (primeLogDivSum x - Real.log x) / Real.log x -
        ∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2) := by
    have h1 : primeLogDivSum x / Real.log x = 1 + (primeLogDivSum x - Real.log x) / Real.log x := by
      field_simp [hlogx.ne']
      ring
    unfold mertensM
    linarith
  rw [hdiff]
  have hbd1 : |(primeLogDivSum x - Real.log x) / Real.log x| ≤ mertensFirstConst / Real.log x := by
    rw [abs_div, abs_of_pos hlogx]
    exact div_le_div_of_nonneg_right (mertens_first (by linarith)) hlogx.le
  have hbd2 : |∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)| ≤
      mertensFirstConst / Real.log x := by
    have h1 := MeasureTheory.abs_integral_le_integral_abs
      (f := fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2))
      (μ := volume.restrict (Set.Ioi x))
    have h2 : ∫ t in Set.Ioi x, |(primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)| ≤
        ∫ t in Set.Ioi x, mertensFirstConst * (t * (Real.log t) ^ 2)⁻¹ := by
      refine MeasureTheory.setIntegral_mono_on hint_rem_x.abs
        ((integrableOn_Ioi_inv_mul_log_sq (by linarith : 1 < x)).const_mul mertensFirstConst)
        measurableSet_Ioi fun t ht => ?_
      have ht1 : 1 ≤ t := by linarith [Set.mem_Ioi.mp ht]
      have hden_pos : 0 < t * (Real.log t) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith [Set.mem_Ioi.mp ht])))
      rw [abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mertens_first ht1) (inv_nonneg.mpr hden_pos.le)
    rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_mul_log_sq (by linarith : 1 < x),
      ← div_eq_mul_inv] at h2
    exact h1.trans h2
  have htri : |(primeLogDivSum x - Real.log x) / Real.log x -
      ∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)| ≤
      |(primeLogDivSum x - Real.log x) / Real.log x| +
      |∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)| := by
    simpa [sub_eq_add_neg, abs_neg] using
      abs_add_le ((primeLogDivSum x - Real.log x) / Real.log x)
        (-(∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)))
  have hCsplit : mertensC / Real.log x =
      mertensFirstConst / Real.log x + mertensFirstConst / Real.log x := by
    unfold mertensC; ring
  linarith

/-- Required Theorem 1: Mertens second theorem for `∑_{p ≤ x} 1/p`. -/
theorem mertens_reciprocal_sum :
    ∃ M C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime, (1 : ℝ) / p -
          (Real.log (Real.log x) + M)| ≤ C / Real.log x :=
  ⟨mertensM, mertensC, mertensC_pos, fun _ hx => mertens_reciprocal_sum_explicit hx⟩

lemma primeRecipSum_sub_lt_bound {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ primeRecipSum x - primeRecipSumLt x ∧
      primeRecipSum x - primeRecipSumLt x ≤ 1 / x := by
  unfold primeRecipSum primeRecipSumLt
  have hceil_le : Nat.ceil x ≤ Nat.floor x + 1 := by
    have hlt : x < ((Nat.floor x + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one x
    exact Nat.ceil_le.mpr hlt.le
  rcases eq_or_lt_of_le hceil_le with heq | hlt
  · rw [heq, sub_self]
    exact ⟨le_rfl, by positivity⟩
  · have hfl_eq : Nat.ceil x = Nat.floor x := by
      have : Nat.floor x ≤ Nat.ceil x := Nat.floor_le_ceil x
      omega
    have hxn : (Nat.floor x : ℝ) = x := by
      have h1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h2 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
      rw [hfl_eq] at h2
      linarith
    rw [hfl_eq, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hp
    · have hnot : Nat.floor x ∉ (Finset.range (Nat.floor x)).filter Nat.Prime := by simp
      rw [Finset.sum_insert hnot, add_sub_cancel_right, hxn]
      exact ⟨by positivity, le_rfl⟩
    · rw [sub_self]
      exact ⟨le_rfl, by positivity⟩

/-- Explicit Mertens second theorem for `primeRecipSumLt x` (`∑_{p < x} 1/p`). -/
theorem mertens_reciprocal_sum_lt {x : ℝ} (hx : 2 ≤ x) :
    |primeRecipSumLt x - (Real.log (Real.log x) + mertensM)| ≤ (mertensC + 1) / Real.log x := by
  have h1 := mertens_reciprocal_sum_explicit hx
  have h2 := primeRecipSum_sub_lt_bound hx
  have hlog_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hinv_le : 1 / x ≤ 1 / Real.log x := one_div_le_one_div_of_le hlog_pos hlog_le
  have hdiff : primeRecipSumLt x - (Real.log (Real.log x) + mertensM) =
      (primeRecipSum x - (Real.log (Real.log x) + mertensM)) -
        (primeRecipSum x - primeRecipSumLt x) := by ring
  rw [hdiff]
  have htri : |(primeRecipSum x - (Real.log (Real.log x) + mertensM)) -
      (primeRecipSum x - primeRecipSumLt x)| ≤
      |primeRecipSum x - (Real.log (Real.log x) + mertensM)| +
      |primeRecipSum x - primeRecipSumLt x| := by
    calc |(primeRecipSum x - (Real.log (Real.log x) + mertensM)) -
            (primeRecipSum x - primeRecipSumLt x)|
        = |(primeRecipSum x - (Real.log (Real.log x) + mertensM)) +
            -(primeRecipSum x - primeRecipSumLt x)| := by rw [sub_eq_add_neg]
      _ ≤ |primeRecipSum x - (Real.log (Real.log x) + mertensM)| +
            |-(primeRecipSum x - primeRecipSumLt x)| := abs_add_le _ _
      _ = |primeRecipSum x - (Real.log (Real.log x) + mertensM)| +
            |primeRecipSum x - primeRecipSumLt x| := by rw [abs_neg]
  rw [abs_of_nonneg h2.1] at htri
  have hsum : (mertensC + 1) / Real.log x = mertensC / Real.log x + 1 / Real.log x := by ring
  linarith

/-- Package `mertens_reciprocal_sum_lt` as `BuchstabSwitching.MertensSumBounds`. -/
theorem chen_mertensSumBounds :
    BuchstabSwitching.MertensSumBounds mertensM
      (fun x => (mertensC + 1) / Real.log x) (fun x => (mertensC + 1) / Real.log x) := by
  intro x hx
  have h := abs_le.mp (mertens_reciprocal_sum_lt hx)
  change Real.log (Real.log x) + mertensM - (mertensC + 1) / Real.log x ≤ primeRecipSumLt x ∧
    primeRecipSumLt x ≤ Real.log (Real.log x) + mertensM + (mertensC + 1) / Real.log x
  constructor <;> linarith

/-! ### 2. Mertens Third Theorem (`M + C₀ = γ`) -/

private noncomputable def mertensLogCorr (p : Nat.Primes) (s : ℝ) : ℝ :=
  -Real.log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s)

private noncomputable def mertensC0 : ℝ :=
  ∑' p : Nat.Primes, mertensLogCorr p 1

private lemma prime_rpow_neg_bounds (p : Nat.Primes) {s : ℝ} (hs : 1 ≤ s) :
    0 < (p : ℝ) ^ (-s) ∧ (p : ℝ) ^ (-s) ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  constructor
  · exact Real.rpow_pos_of_pos hp_pos _
  · calc (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 / (p : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2

private lemma mertensLogCorr_bounds (p : Nat.Primes) {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ mertensLogCorr p s ∧ mertensLogCorr p s ≤ (p : ℝ) ^ (-2 : ℝ) := by
  set x : ℝ := (p : ℝ) ^ (-s)
  have hx := prime_rpow_neg_bounds p hs
  have h1mx : 0 < 1 - x := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_le
  unfold mertensLogCorr
  constructor
  · have hlog := Real.log_le_sub_one_of_pos h1mx
    linarith
  · have hle := BuchstabSwitching.neg_log_one_sub_le hx.1.le (by linarith : x < 1)
    have hden : (1 : ℝ) ≤ 2 * (1 - x) := by linarith
    have hdiv : x ^ 2 / (2 * (1 - x)) ≤ x ^ 2 := div_le_self (sq_nonneg x) hden
    have hx2 : x ^ 2 = (p : ℝ) ^ (-(2 * s)) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      congr 1; push_cast; ring
    have hpow : (p : ℝ) ^ (-(2 * s)) ≤ (p : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    linarith

private lemma summable_mertensLogCorr {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun p : Nat.Primes => mertensLogCorr p s) := by
  have hdom : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-2 : ℝ)) :=
    Nat.Primes.summable_rpow.mpr (by norm_num)
  exact hdom.of_nonneg_of_le (fun p => (mertensLogCorr_bounds p hs).1)
    (fun p => (mertensLogCorr_bounds p hs).2)

private lemma tendsto_mertensLogCorr_tsum :
    Tendsto (fun s : ℝ => ∑' p : Nat.Primes, mertensLogCorr p s) (𝓝[>] 1) (𝓝 mertensC0) := by
  unfold mertensC0
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun p : Nat.Primes => (p : ℝ) ^ (-2 : ℝ))
    (Nat.Primes.summable_rpow.mpr (by norm_num)) ?_ ?_
  · intro p
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    have h1m : 1 - (p : ℝ) ^ (-(1 : ℝ)) ≠ 0 := by
      have := (prime_rpow_neg_bounds p le_rfl).2
      linarith
    have hcont_rpow : ContinuousAt (fun s : ℝ => (p : ℝ) ^ (-s)) 1 :=
      continuousAt_const.rpow continuousAt_id.neg (Or.inl hp_pos.ne')
    have hcont_log : ContinuousAt (fun s : ℝ => Real.log (1 - (p : ℝ) ^ (-s))) 1 :=
      ContinuousAt.log (continuousAt_const.sub hcont_rpow) h1m
    have hcont : ContinuousAt (fun s : ℝ => mertensLogCorr p s) 1 :=
      hcont_log.neg.sub hcont_rpow
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    intro p
    have hb := mertensLogCorr_bounds p hs.le
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2

private lemma real_eulerProduct_log_eq {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-s))) =
      Real.log (∑' n : ℕ, 1 / (n : ℝ) ^ s) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have heuler := riemannZeta_eulerProduct_exp_log hsC
  rw [zeta_eq_tsum_one_div_nat_cpow hsC] at heuler
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) =
        ((-Real.log (1 - (p : ℝ) ^ (-s)) : ℝ) : ℂ) := by
    intro p
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
    have h1mx_pos : 0 < 1 - (p : ℝ) ^ (-s) := by
      have := (prime_rpow_neg_bounds p hs.le).2; linarith
    have hcpow : ((p : ℕ) : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp_nn]
    rw [hcpow, show (1 : ℂ) - (((p : ℝ) ^ (-s) : ℝ) : ℂ) = ((1 - (p : ℝ) ^ (-s) : ℝ) : ℂ) by
      push_cast; rfl]
    rw [← Complex.ofReal_log h1mx_pos.le]
    push_cast; rfl
  have hlhs : Complex.exp (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ)))) =
      ((Real.exp (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-s))) : ℝ) : ℂ) := by
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, Complex.ofReal_exp]
  have hrhs : ∑' n : ℕ, 1 / (n : ℂ) ^ (s : ℂ) =
      ((∑' n : ℕ, 1 / (n : ℝ) ^ s : ℝ) : ℂ) := by
    have hn : ∀ n : ℕ, 1 / (n : ℂ) ^ (s : ℂ) = ((1 / (n : ℝ) ^ s : ℝ) : ℂ) := by
      intro n
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast; rfl
    simp_rw [hn]
    rw [← Complex.ofReal_tsum]
  rw [hlhs, hrhs] at heuler
  have hreal := Complex.ofReal_injective heuler
  rw [← hreal, Real.log_exp]

private lemma tendsto_prime_neg_log_add_log :
    Tendsto (fun s : ℝ =>
      (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-s))) + Real.log (s - 1))
      (𝓝[>] 1) (𝓝 0) := by
  have hzeta := tendsto_sub_mul_tsum_nat_rpow
  have hlog : Tendsto (fun s : ℝ => Real.log ((s - 1) * ∑' n : ℕ, 1 / (n : ℝ) ^ s))
      (𝓝[>] 1) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hzeta
  rw [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hs1 : 0 < s - 1 := by linarith
  have hts_pos : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
    have hsumm : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) := by
      simpa [one_div] using Real.summable_nat_rpow_inv.mpr hs
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / (1 : ℝ) ^ s)
      (hsumm.le_tsum 1 fun n _ => by positivity)
  rw [Real.log_mul hs1.ne' hts_pos.ne', real_eulerProduct_log_eq hs, add_comm]

private lemma prime_rpow_tsum_eq_integral {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, (p : ℝ) ^ (-s)) =
      (s - 1) * ∫ t in Set.Ioi (2 : ℝ), primeRecipSum t * t ^ (-s) := by
  let c : ℕ → ℝ := fun k => if k.Prime then (1 : ℝ) / (k : ℝ) else 0
  let f : ℝ → ℝ := fun t => t ^ (1 - s)
  have hc0 : c 0 = 0 := by simp [c]
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = primeRecipSum t := by
    intro t
    unfold primeRecipSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => rfl
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  have hf_diff : ∀ t ∈ Set.Ici (1 : ℝ), DifferentiableAt ℝ f t := fun t ht =>
    (Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl (by linarith [Set.mem_Ici.mp ht]))).differentiableAt
  have hderiv_f : ∀ t : ℝ, 0 < t → deriv f t = (1 - s) * t ^ (-s) := by
    intro t ht
    have hd := Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl ht.ne')
    rw [hd.deriv]
    congr 1; ring_nf
  have hf_int : LocallyIntegrableOn (deriv f) (Set.Ici 1) := by
    have hcont : ContinuousOn (fun t : ℝ => (1 - s) * t ^ (-s)) (Set.Ici 1) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht0))).continuousWithinAt
    exact (hcont.congr fun t ht => hderiv_f t (by linarith [Set.mem_Ici.mp ht])).locallyIntegrableOn
      measurableSet_Ici
  have hA_bound : ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 2 ≤ t → |primeRecipSum t| ≤ B * Real.log t := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hCpos : 0 < mertensC := mertensC_pos
    refine ⟨1 + |mertensM| / Real.log 2 + mertensC / (Real.log 2) ^ 2, by positivity, fun t ht => ?_⟩
    have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlog2 hlogt
    have hmr := mertens_reciprocal_sum_explicit ht
    have hll : |Real.log (Real.log t)| ≤ Real.log t := by
      rw [abs_le]
      have h1 : Real.log (Real.log t) ≤ Real.log t := by
        linarith [Real.log_le_sub_one_of_pos hlogt_pos]
      have h2 : -Real.log t ≤ Real.log (Real.log t) := by
        rcases le_or_gt 1 (Real.log t) with hge | hlt
        · have : 0 ≤ Real.log (Real.log t) := Real.log_nonneg hge
          linarith
        · have hlow : Real.log (Real.log 2) ≤ Real.log (Real.log t) :=
            Real.log_le_log hlog2 hlogt
          have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
            have h1 : Real.exp (1 / 2) < 2 := by
              have hsq : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
                rw [← Real.exp_nat_mul]
                norm_num
                linarith [Real.exp_one_lt_d9]
              nlinarith [Real.exp_pos (1 / 2)]
            calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
              _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) h1
          have hll2 : -Real.log 2 < Real.log (Real.log 2) := by
            have : Real.log (1 / 2 : ℝ) < Real.log (Real.log 2) :=
              Real.log_lt_log (by norm_num) hlog2_gt
            rwa [one_div, Real.log_inv] at this
          linarith
      exact ⟨h2, h1⟩
    have htri : |primeRecipSum t| ≤
        |primeRecipSum t - (Real.log (Real.log t) + mertensM)| + |Real.log (Real.log t)| + |mertensM| := by
      have hsub := abs_add_le (primeRecipSum t - (Real.log (Real.log t) + mertensM))
        (Real.log (Real.log t) + mertensM)
      rw [sub_add_cancel] at hsub
      have hadd := abs_add_le (Real.log (Real.log t)) mertensM
      linarith
    have hM_le : |mertensM| ≤ (|mertensM| / Real.log 2) * Real.log t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlogt (abs_nonneg _)
    have hC_le : mertensC / Real.log t ≤ (mertensC / (Real.log 2) ^ 2) * Real.log t := by
      have h1 : mertensC / Real.log t ≤ mertensC / Real.log 2 :=
        div_le_div_of_nonneg_left mertensC_pos.le hlog2 hlogt
      have h2 : mertensC / Real.log 2 ≤ (mertensC / (Real.log 2) ^ 2) * Real.log t := by
        have heq : (mertensC / (Real.log 2) ^ 2) * Real.log t =
            (mertensC / Real.log 2) * (Real.log t / Real.log 2) := by ring
        rw [heq]
        have hge1 : 1 ≤ Real.log t / Real.log 2 := (one_le_div hlog2).mpr hlogt
        exact le_mul_of_one_le_right (div_nonneg mertensC_pos.le hlog2.le) hge1
      exact h1.trans h2
    linarith
  rcases hA_bound with ⟨B, hBpos, hB⟩
  have hlim : Tendsto (fun n : ℕ => f (n : ℝ) * ∑ k ∈ Finset.Icc 0 n, c k) atTop (𝓝 0) := by
    have hlog_o := isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < s - 1)
    have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (s - 1)) atTop (𝓝 0) := by
      rw [Asymptotics.isLittleO_iff_tendsto'] at hlog_o
      · exact hlog_o
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx hzero
        exact absurd hzero (Real.rpow_pos_of_pos hx _).ne'
    have h0' : Tendsto (fun n : ℕ => B * (Real.log (n : ℝ) / (n : ℝ) ^ (s - 1))) atTop (𝓝 0) := by
      simpa using (h0.comp tendsto_natCast_atTop_atTop).const_mul B
    refine squeeze_zero_norm' ?_ h0'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfn_pos : 0 < f (n : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfn_pos, show ∑ k ∈ Finset.Icc 0 n, c k =
      primeRecipSum (n : ℝ) by rw [← hsum_c (n : ℝ), Nat.floor_natCast]]
    have hle := mul_le_mul_of_nonneg_left (hB (n : ℝ) hn2) hfn_pos.le
    refine hle.trans_eq ?_
    dsimp only [f]
    rw [show 1 - s = -(s - 1) by ring, Real.rpow_neg (by linarith)]
    ring
  have hε : 0 < (s - 1) / 2 := by linarith
  have hg_dom : (fun t : ℝ => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =O[atTop]
      (fun t : ℝ => t ^ (-(1 + (s - 1) / 2))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(s - 1) * B * (2 / (s - 1)), ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    rw [hderiv_f t (by linarith), hsum_c t, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_neg (by linarith : 1 - s < 0),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    have hlog_le : Real.log t ≤ t ^ ((s - 1) / 2) / ((s - 1) / 2) :=
      Real.log_le_rpow_div (by linarith) hε
    have h1 : -(1 - s) * t ^ (-s) * |primeRecipSum t| ≤
        (s - 1) * t ^ (-s) * (B * (t ^ ((s - 1) / 2) / ((s - 1) / 2))) := by
      have hBt := (hB t ht).trans (mul_le_mul_of_nonneg_left hlog_le hBpos.le)
      have hnn : 0 ≤ (s - 1) * t ^ (-s) := by positivity
      have : -(1 - s) = s - 1 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hBt hnn
    refine h1.trans_eq ?_
    have hpow : t ^ (-s) * t ^ ((s - 1) / 2) = t ^ (-(1 + (s - 1) / 2)) := by
      rw [← Real.rpow_add (by linarith)]
      congr 1; ring
    have hs1 : s - 1 ≠ 0 := by linarith
    calc (s - 1) * t ^ (-s) * (B * (t ^ ((s - 1) / 2) / ((s - 1) / 2)))
        = (s - 1) * B * (2 / (s - 1)) * (t ^ (-s) * t ^ ((s - 1) / 2)) := by
          field_simp [hs1]
      _ = (s - 1) * B * (2 / (s - 1)) * t ^ (-(1 + (s - 1) / 2)) := by rw [hpow]
  have hg_int : IntegrableAtFilter (fun t : ℝ => t ^ (-(1 + (s - 1) / 2))) atTop := by
    refine ⟨Set.Ioi 1, Ioi_mem_atTop 1, ?_⟩
    exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have habel := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ c hc0 hf_diff hf_int hlim hg_dom hg_int
  have htsum_lim : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, f (k : ℝ) * c k) atTop
      (𝓝 (∑' p : Nat.Primes, (p : ℝ) ^ (-s))) := by
    have hsumm : Summable (fun n : ℕ => if n.Prime then (n : ℝ) ^ (-s) else 0) :=
      (Nat.Primes.summable_iff_summable_ite _).mp (Nat.Primes.summable_rpow.mpr (by linarith))
    have h1 := hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [← Nat.Primes.tsum_eq_tsum_ite] at h1
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_apply]
    refine Finset.sum_congr (by ext k; simp only [Finset.mem_range, Finset.mem_Icc]; omega) fun k _ => ?_
    dsimp only [f, c]
    split_ifs with hp
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hp.pos
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hk_pos]
      congr 1; ring
    · simp
  have heq := tendsto_nhds_unique htsum_lim habel
  have hint_eq : ∫ t in Set.Ioi (1 : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      (1 - s) * ∫ t in Set.Ioi (2 : ℝ), primeRecipSum t * t ^ (-s) := by
    have hcongr : ∫ t in Set.Ioi (1 : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        (1 - s) * ∫ t in Set.Ioi (1 : ℝ), primeRecipSum t * t ^ (-s) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hderiv_f t (by linarith [Set.mem_Ioi.mp ht]), hsum_c t]
      ring
    rw [hcongr]
    congr 1
    have hint1 : IntegrableOn (fun t : ℝ => primeRecipSum t * t ^ (-s)) (Set.Ioi 1) := by
      have hloc := (locallyIntegrableOn_mul_sum_Icc c zero_le_one hf_int).integrableOn_of_isBigO_atTop
        hg_dom hg_int
      rw [integrableOn_Ici_iff_integrableOn_Ioi] at hloc
      have hdiv : IntegrableOn (fun t : ℝ => (1 - s)⁻¹ * (deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k))
          (Set.Ioi 1) := hloc.const_mul (1 - s)⁻¹
      refine MeasureTheory.IntegrableOn.congr_fun hdiv (fun t ht => ?_) measurableSet_Ioi
      rw [hderiv_f t (by linarith [Set.mem_Ioi.mp ht]), hsum_c t]
      have hs1 : (1 - s) ≠ 0 := by linarith
      field_simp [hs1]
    have hu : Set.Ioc (1 : ℝ) 2 ∪ Set.Ioi 2 = Set.Ioi 1 := Set.Ioc_union_Ioi_eq_Ioi one_le_two
    rw [← hu, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint1.mono_set Set.Ioc_subset_Ioi_self) (hint1.mono_set (Set.Ioi_subset_Ioi one_le_two))]
    have hzero : ∫ t in Set.Ioc (1 : ℝ) 2, primeRecipSum t * t ^ (-s) = 0 := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hfl : Nat.floor t = 1 := Nat.floor_eq_iff (by linarith [ht.1]) |>.mpr
        ⟨by norm_num; exact ht.1.le, by norm_num; exact ht.2⟩
      have hp0 : primeRecipSum t = 0 := by
        unfold primeRecipSum
        rw [hfl]
        have hemp : (Finset.range 2).filter Nat.Prime = ∅ := by decide
        rw [hemp, Finset.sum_empty]
      rw [hp0, zero_mul]
    rw [hzero, zero_add]
  rw [hint_eq] at heq
  linarith

private lemma tendsto_prime_rpow_add_log :
    Tendsto (fun s : ℝ => (∑' p : Nat.Primes, (p : ℝ) ^ (-s)) + Real.log (s - 1))
      (𝓝[>] 1) (𝓝 (mertensM - Real.eulerMascheroniConstant)) := by
  let E : ℝ → ℝ := fun t => primeRecipSum t - Real.log (Real.log t) - mertensM
  have h1 : Tendsto (fun s : ℝ => (s - 1) * ∫ t in Set.Ioc (1 : ℝ) 2,
      Real.log (Real.log t) * t ^ (-s)) (𝓝[>] 1) (𝓝 0) := by
    have hint2 : IntegrableOn (fun t : ℝ => Real.log (Real.log t) * t ^ (-2 : ℝ)) (Set.Ioc 1 2) :=
      (Real.integrableOn_log_log_mul_rpow (by norm_num : (1 : ℝ) < 2)).mono_set Set.Ioc_subset_Ioi_self
    set B0 : ℝ := 4 * ∫ t in Set.Ioc (1 : ℝ) 2, |Real.log (Real.log t) * t ^ (-2 : ℝ)|
    have hB0_lim : Tendsto (fun s : ℝ => (s - 1) * B0) (𝓝[>] 1) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ => (s - 1) * B0) (𝓝 1) (𝓝 ((1 - 1) * B0)) :=
        ((continuous_id.sub continuous_const).mul continuous_const).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hB0_lim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s hs
    have hs1 : 0 < s - 1 := by linarith [hs.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs1]
    refine mul_le_mul_of_nonneg_left ?_ hs1.le
    have hints : IntegrableOn (fun t : ℝ => Real.log (Real.log t) * t ^ (-s)) (Set.Ioc 1 2) :=
      (Real.integrableOn_log_log_mul_rpow hs.1).mono_set Set.Ioc_subset_Ioi_self
    calc |∫ t in Set.Ioc (1 : ℝ) 2, Real.log (Real.log t) * t ^ (-s)|
        ≤ ∫ t in Set.Ioc (1 : ℝ) 2, |Real.log (Real.log t) * t ^ (-s)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc (1 : ℝ) 2, 4 * |Real.log (Real.log t) * t ^ (-2 : ℝ)| := by
          refine MeasureTheory.setIntegral_mono_on hints.abs (hint2.abs.const_mul 4)
            measurableSet_Ioc fun t ht => ?_
          have ht1 : 1 < t := ht.1
          have ht2 : t ≤ 2 := ht.2
          have ht_pos : 0 < t := by linarith
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos (-s)),
            abs_of_pos (Real.rpow_pos_of_pos ht_pos (-2 : ℝ))]
          have hpow : t ^ (-s) ≤ 4 * t ^ (-2 : ℝ) := by
            have hle1 : t ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
            have hsq : t ^ (2 : ℝ) ≤ 4 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              nlinarith
            have hge1 : 1 ≤ 4 * t ^ (-2 : ℝ) := by
              rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv,
                one_le_div (Real.rpow_pos_of_pos ht_pos _)]
              exact hsq
            linarith
          have hmul := mul_le_mul_of_nonneg_left hpow (abs_nonneg (Real.log (Real.log t)))
          linarith
      _ = B0 := MeasureTheory.integral_const_mul _ _
  have h2 : Tendsto (fun s : ℝ => mertensM * (2 : ℝ) ^ (1 - s)) (𝓝[>] 1) (𝓝 mertensM) := by
    have hcont : ContinuousAt (fun s : ℝ => mertensM * (2 : ℝ) ^ (1 - s)) 1 :=
      continuousAt_const.mul (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id)
        (Or.inl (by norm_num)))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun s : ℝ => (s - 1) * ∫ t in Set.Ioi (2 : ℝ), E t * t ^ (-s))
      (𝓝[>] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set T : ℝ := max 2 (Real.exp (2 * mertensC / ε))
    have hT2 : 2 ≤ T := le_max_left _ _
    have hTpos : 0 < T := by linarith
    have hlogT : 2 * mertensC / ε ≤ Real.log T := by
      calc 2 * mertensC / ε = Real.log (Real.exp (2 * mertensC / ε)) := (Real.log_exp _).symm
        _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have hCT : mertensC / Real.log T ≤ ε / 2 := by
      rw [div_le_iff₀ hlogT_pos]
      have hmul : (2 * mertensC / ε) * (ε / 2) = mertensC := by field_simp [hε.ne']
      nlinarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    set K : ℝ := (T - 2) * (mertensC / Real.log 2) + 1
    have hK_pos : 0 < K := by
      have : 0 ≤ (T - 2) * (mertensC / Real.log 2) :=
        mul_nonneg (by linarith) (div_nonneg mertensC_pos.le hlog2.le)
      linarith
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right (1 : ℝ) (div_pos (half_pos hε) hK_pos))]
      with s hs
    have hs1 : 0 < s - 1 := by linarith [hs.1]
    have hE_int : IntegrableOn (fun t : ℝ => E t * t ^ (-s)) (Set.Ioi 2) := by
      have hdom := (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) zero_lt_two).const_mul
        (mertensC / Real.log 2)
      refine hdom.mono' ?_ ?_
      · have hm : Measurable (fun t : ℝ => E t * t ^ (-s)) :=
          ((measurable_primeRecipSum.sub (Real.measurable_log.comp Real.measurable_log)).sub
            measurable_const).mul (measurable_id.pow_const (-s))
        exact hm.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht2 : 2 ≤ t := (Set.mem_Ioi.mp ht).le
        have hmr := mertens_reciprocal_sum_explicit ht2
        have hE_le : |E t| ≤ mertensC / Real.log 2 := by
          have : E t = primeRecipSum t - (Real.log (Real.log t) + mertensM) := by dsimp [E]; ring
          rw [this]
          exact hmr.trans (div_le_div_of_nonneg_left mertensC_pos.le hlog2
            (Real.log_le_log (by norm_num) ht2))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
        exact mul_le_mul_of_nonneg_right hE_le (Real.rpow_pos_of_pos (by linarith) _).le
    have hu : Set.Ioc (2 : ℝ) T ∪ Set.Ioi T = Set.Ioi 2 := Set.Ioc_union_Ioi_eq_Ioi hT2
    have hsp : ∫ t in Set.Ioi (2 : ℝ), E t * t ^ (-s) =
        (∫ t in Set.Ioc (2 : ℝ) T, E t * t ^ (-s)) + (∫ t in Set.Ioi T, E t * t ^ (-s)) := by
      rw [← hu]
      exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hE_int.mono_set Set.Ioc_subset_Ioi_self) (hE_int.mono_set (Set.Ioi_subset_Ioi hT2))
    have hpart1 : |∫ t in Set.Ioc (2 : ℝ) T, E t * t ^ (-s)| ≤ (T - 2) * (mertensC / Real.log 2) := by
      calc |∫ t in Set.Ioc (2 : ℝ) T, E t * t ^ (-s)|
          ≤ ∫ t in Set.Ioc (2 : ℝ) T, |E t * t ^ (-s)| := MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ _ in Set.Ioc (2 : ℝ) T, (mertensC / Real.log 2) := by
            refine MeasureTheory.setIntegral_mono_on (hE_int.mono_set Set.Ioc_subset_Ioi_self).abs
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht => ?_
            have ht2 : 2 ≤ t := ht.1.le
            have hE_le : |E t| ≤ mertensC / Real.log 2 := by
              have : E t = primeRecipSum t - (Real.log (Real.log t) + mertensM) := by dsimp [E]; ring
              rw [this]
              exact (mertens_reciprocal_sum_explicit ht2).trans
                (div_le_div_of_nonneg_left mertensC_pos.le hlog2 (Real.log_le_log (by norm_num) ht2))
            have hpow_le : t ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
            exact (mul_le_mul_of_nonneg_right hE_le (Real.rpow_pos_of_pos (by linarith) _).le).trans
              (mul_le_of_le_one_right (div_nonneg mertensC_pos.le hlog2.le) hpow_le)
        _ = (T - 2) * (mertensC / Real.log 2) := by
            rw [← intervalIntegral.integral_of_le hT2, intervalIntegral.integral_const, smul_eq_mul]
    have hpart2 : |∫ t in Set.Ioi T, E t * t ^ (-s)| ≤ (ε / 2) * (T ^ (1 - s) / (s - 1)) := by
      calc |∫ t in Set.Ioi T, E t * t ^ (-s)|
          ≤ ∫ t in Set.Ioi T, |E t * t ^ (-s)| := MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioi T, (ε / 2) * t ^ (-s) := by
            refine MeasureTheory.setIntegral_mono_on (hE_int.mono_set (Set.Ioi_subset_Ioi hT2)).abs
              ((integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) hTpos).const_mul _)
              measurableSet_Ioi fun t ht => ?_
            have htT : T ≤ t := (Set.mem_Ioi.mp ht).le
            have hE_le : |E t| ≤ ε / 2 := by
              have : E t = primeRecipSum t - (Real.log (Real.log t) + mertensM) := by dsimp [E]; ring
              rw [this]
              exact ((mertens_reciprocal_sum_explicit (hT2.trans htT)).trans
                (div_le_div_of_nonneg_left mertensC_pos.le hlogT_pos (Real.log_le_log hTpos htT))).trans hCT
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
            exact mul_le_mul_of_nonneg_right hE_le (Real.rpow_pos_of_pos (by linarith) _).le
        _ = (ε / 2) * (T ^ (1 - s) / (s - 1)) := by
            rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s < -1) hTpos]
            congr 1
            have hpow : (-s + 1 : ℝ) = 1 - s := by ring
            rw [hpow]
            have hs1' : 1 - s ≠ 0 := by linarith
            field_simp [hs1.ne', hs1']
            ring
    have hTpow : T ^ (1 - s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hs1, hsp]
    have htri := abs_add_le (∫ t in Set.Ioc (2 : ℝ) T, E t * t ^ (-s))
      (∫ t in Set.Ioi T, E t * t ^ (-s))
    have hm1 : (s - 1) * ((T - 2) * (mertensC / Real.log 2)) < ε / 2 := by
      have hs_lt : s - 1 < (ε / 2) / K := by linarith [hs.2]
      have h1 : (s - 1) * K < ε / 2 := (lt_div_iff₀ hK_pos).mp hs_lt
      have hle : (T - 2) * (mertensC / Real.log 2) < K := by dsimp [K]; linarith
      nlinarith
    have hm2 : (s - 1) * ((ε / 2) * (T ^ (1 - s) / (s - 1))) ≤ ε / 2 := by
      have : (s - 1) * ((ε / 2) * (T ^ (1 - s) / (s - 1))) = (ε / 2) * T ^ (1 - s) := by
        field_simp [hs1.ne']
      rw [this]
      exact mul_le_of_le_one_right (half_pos hε).le hTpow
    have hmul_le : (s - 1) * (|∫ t in Set.Ioc (2 : ℝ) T, E t * t ^ (-s)| +
        |∫ t in Set.Ioi T, E t * t ^ (-s)|) ≤
        (s - 1) * ((T - 2) * (mertensC / Real.log 2)) +
        (s - 1) * ((ε / 2) * (T ^ (1 - s) / (s - 1))) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hs1.le
    have hmul_tri : (s - 1) * |(∫ t in Set.Ioc (2 : ℝ) T, E t * t ^ (-s)) +
        (∫ t in Set.Ioi T, E t * t ^ (-s))| ≤
        (s - 1) * (|∫ t in Set.Ioc (2 : ℝ) T, E t * t ^ (-s)| +
        |∫ t in Set.Ioi T, E t * t ^ (-s)|) :=
      mul_le_mul_of_nonneg_left htri hs1.le
    linarith
  have hcomb : Tendsto (fun s : ℝ =>
      -Real.eulerMascheroniConstant -
        (s - 1) * (∫ t in Set.Ioc (1 : ℝ) 2, Real.log (Real.log t) * t ^ (-s)) +
        mertensM * (2 : ℝ) ^ (1 - s) +
        (s - 1) * (∫ t in Set.Ioi (2 : ℝ), E t * t ^ (-s)))
      (𝓝[>] 1) (𝓝 (mertensM - Real.eulerMascheroniConstant)) := by
    have hlim := (((tendsto_const_nhds (x := -Real.eulerMascheroniConstant)).sub h1).add h2).add h3
    rw [show -Real.eulerMascheroniConstant - 0 + mertensM + 0 =
        mertensM - Real.eulerMascheroniConstant by ring] at hlim
    exact hlim
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [prime_rpow_tsum_eq_integral hs]
  have hint_ll1 : IntegrableOn (fun t : ℝ => Real.log (Real.log t) * t ^ (-s)) (Set.Ioi 1) :=
    Real.integrableOn_log_log_mul_rpow hs
  have hint_ll2 : IntegrableOn (fun t : ℝ => Real.log (Real.log t) * t ^ (-s)) (Set.Ioi 2) :=
    hint_ll1.mono_set (Set.Ioi_subset_Ioi one_le_two)
  have hint_M2 : IntegrableOn (fun t : ℝ => mertensM * t ^ (-s)) (Set.Ioi 2) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) zero_lt_two).const_mul mertensM
  have hint_llM : IntegrableOn (fun t : ℝ =>
      Real.log (Real.log t) * t ^ (-s) + mertensM * t ^ (-s)) (Set.Ioi 2) :=
    hint_ll2.add hint_M2
  have hint_E2 : IntegrableOn (fun t : ℝ => E t * t ^ (-s)) (Set.Ioi 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdom := (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) zero_lt_two).const_mul
      (mertensC / Real.log 2)
    refine hdom.mono' ?_ ?_
    · have hm : Measurable (fun t : ℝ => E t * t ^ (-s)) :=
        ((measurable_primeRecipSum.sub (Real.measurable_log.comp Real.measurable_log)).sub
          measurable_const).mul (measurable_id.pow_const (-s))
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht2 : 2 ≤ t := (Set.mem_Ioi.mp ht).le
      have hE_le : |E t| ≤ mertensC / Real.log 2 := by
        have : E t = primeRecipSum t - (Real.log (Real.log t) + mertensM) := by dsimp [E]; ring
        rw [this]
        exact (mertens_reciprocal_sum_explicit ht2).trans
          (div_le_div_of_nonneg_left mertensC_pos.le hlog2 (Real.log_le_log (by norm_num) ht2))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      exact mul_le_mul_of_nonneg_right hE_le (Real.rpow_pos_of_pos (by linarith) _).le
  have hsp_fun : ∫ t in Set.Ioi (2 : ℝ), primeRecipSum t * t ^ (-s) =
      (∫ t in Set.Ioi (2 : ℝ), Real.log (Real.log t) * t ^ (-s)) +
      (∫ t in Set.Ioi (2 : ℝ), mertensM * t ^ (-s)) +
      (∫ t in Set.Ioi (2 : ℝ), E t * t ^ (-s)) := by
    rw [← MeasureTheory.integral_add hint_ll2 hint_M2,
      ← MeasureTheory.integral_add hint_llM hint_E2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp only [E]; ring
  have hsp_ll : ∫ t in Set.Ioi (1 : ℝ), Real.log (Real.log t) * t ^ (-s) =
      (∫ t in Set.Ioc (1 : ℝ) 2, Real.log (Real.log t) * t ^ (-s)) +
      (∫ t in Set.Ioi (2 : ℝ), Real.log (Real.log t) * t ^ (-s)) := by
    have hu : Set.Ioc (1 : ℝ) 2 ∪ Set.Ioi 2 = Set.Ioi 1 := Set.Ioc_union_Ioi_eq_Ioi one_le_two
    rw [← hu]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_ll1.mono_set Set.Ioc_subset_Ioi_self) hint_ll2
  have hM_val : (s - 1) * ∫ t in Set.Ioi (2 : ℝ), mertensM * t ^ (-s) =
      mertensM * (2 : ℝ) ^ (1 - s) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s < -1) zero_lt_two]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hs1' : 1 - s ≠ 0 := by linarith
    have hpow : (-s + 1 : ℝ) = 1 - s := by ring
    rw [hpow]
    field_simp [hs1, hs1']
    ring
  have hgamma := Real.eulerMascheroniConstant_eq_neg_integral_log_log hs
  have hsp_ll_mul : (s - 1) * (∫ t in Set.Ioi (1 : ℝ), Real.log (Real.log t) * t ^ (-s)) =
      (s - 1) * (∫ t in Set.Ioc (1 : ℝ) 2, Real.log (Real.log t) * t ^ (-s)) +
      (s - 1) * (∫ t in Set.Ioi (2 : ℝ), Real.log (Real.log t) * t ^ (-s)) := by
    rw [hsp_ll, mul_add]
  have hll_val : (s - 1) * (∫ t in Set.Ioi (2 : ℝ), Real.log (Real.log t) * t ^ (-s)) +
      Real.log (s - 1) =
      -Real.eulerMascheroniConstant -
        (s - 1) * (∫ t in Set.Ioc (1 : ℝ) 2, Real.log (Real.log t) * t ^ (-s)) := by
    linarith
  rw [hsp_fun, mul_add, mul_add]
  linarith

theorem mertensM_add_mertensC0 : mertensM + mertensC0 = Real.eulerMascheroniConstant := by
  have hA := tendsto_prime_neg_log_add_log
  have hB : Tendsto (fun s : ℝ =>
      (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-s))) + Real.log (s - 1))
      (𝓝[>] 1) (𝓝 (mertensM - Real.eulerMascheroniConstant + mertensC0)) := by
    refine (tendsto_prime_rpow_add_log.add tendsto_mertensLogCorr_tsum).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hs1 : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-s)) :=
      Nat.Primes.summable_rpow.mpr (by linarith)
    have hs2 : Summable (fun p : Nat.Primes => mertensLogCorr p s) :=
      summable_mertensLogCorr hs.le
    have hadd := (hs1.tsum_add hs2).symm
    have heq : (fun p : Nat.Primes => (p : ℝ) ^ (-s) + mertensLogCorr p s) =
        (fun p : Nat.Primes => -Real.log (1 - (p : ℝ) ^ (-s))) := by
      ext p; unfold mertensLogCorr; ring
    rw [heq] at hadd
    linarith
  have hu := tendsto_nhds_unique hA hB
  linarith

/-- Required Theorem 2: Mertens third theorem asymptotic. -/
theorem mertens_third_asymptotic :
    Tendsto
      (fun z : ℝ => (Real.log z) * ∏ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime,
        (1 - 1 / (p : ℝ)))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hsum1 : Tendsto (fun z : ℝ => primeRecipSumLt z - Real.log (Real.log z))
      atTop (𝓝 mertensM) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop (max 2 (Real.exp ((mertensC + 1) / ε + 1)))] with z hz
    have hz2 : 2 ≤ z := (le_max_left _ _).trans hz
    have hlogz : (mertensC + 1) / ε + 1 ≤ Real.log z := by
      calc (mertensC + 1) / ε + 1 = Real.log (Real.exp ((mertensC + 1) / ε + 1)) := (Real.log_exp _).symm
        _ ≤ Real.log z := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hz)
    have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
    rw [Real.dist_eq]
    have hmr := mertens_reciprocal_sum_lt hz2
    have hrew : primeRecipSumLt z - Real.log (Real.log z) - mertensM =
        primeRecipSumLt z - (Real.log (Real.log z) + mertensM) := by ring
    rw [hrew]
    refine hmr.trans_lt ?_
    rw [div_lt_iff₀ hlogz_pos]
    have : ((mertensC + 1) / ε) * ε = mertensC + 1 := by field_simp [hε.ne']
    nlinarith
  have hsum2 : Tendsto (fun z : ℝ =>
      ∑ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime,
        (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)))
      atTop (𝓝 mertensC0) := by
    let g : ℕ → ℝ := fun p => if p.Prime then -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) else 0
    have hsumm_p : Summable (fun p : Nat.Primes => -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) := by
      convert summable_mertensLogCorr le_rfl using 1
      ext p; unfold mertensLogCorr; rw [Real.rpow_neg_one, one_div]
    have hsumm_n : Summable g := (Nat.Primes.summable_iff_summable_ite _).mp hsumm_p
    have hC0_eq : mertensC0 = ∑' n : ℕ, g n := by
      unfold mertensC0
      rw [← Nat.Primes.tsum_eq_tsum_ite]
      refine tsum_congr fun p => ?_
      unfold mertensLogCorr
      rw [Real.rpow_neg_one, one_div]
    rw [hC0_eq]
    have hceil_atTop : Tendsto (fun z : ℝ => Nat.ceil z) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N => ⟨(N : ℝ), fun z hz => by
        have h1 : (N : ℝ) ≤ (Nat.ceil z : ℝ) := hz.trans (Nat.le_ceil z)
        exact_mod_cast h1⟩
    have hlim := hsumm_n.hasSum.tendsto_sum_nat.comp hceil_atTop
    refine hlim.congr fun z => ?_
    dsimp only [Function.comp_apply, g]
    rw [Finset.sum_filter]
  have htot : Tendsto (fun z : ℝ =>
      (primeRecipSumLt z - Real.log (Real.log z)) +
        ∑ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime,
          (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    rw [← mertensM_add_mertensC0]
    exact hsum1.add hsum2
  have hexp := (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp htot
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
  dsimp only [Function.comp_apply]
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hprod_pos : ∀ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime, 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hsum_combine :
      -((primeRecipSumLt z - Real.log (Real.log z)) +
          ∑ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime,
            (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))) =
      Real.log (Real.log z) +
        ∑ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime, Real.log (1 - 1 / (p : ℝ)) := by
    unfold primeRecipSumLt
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [hsum_combine, Real.exp_add, Real.exp_log hlogz_pos, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun p hp => Real.exp_log (hprod_pos p hp)

end ChenMertens
