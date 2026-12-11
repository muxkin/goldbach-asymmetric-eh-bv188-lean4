import Mathlib

namespace ExceptionalModuli

open Finset
open scoped BigOperators

/-! ### 1. Markov exceptional-modulus count, regrouping, CRT, and square hits -/

/-- A single Markov step, with a threshold lowered uniformly over the modulus range.
The error function may already include a maximum over all reduced residue classes. -/
theorem card_bad_moduli_le
    (D : Finset ℕ) (R : ℕ → ℝ) (T X L C : ℝ)
    (hD : ∀ d ∈ D, 0 < (d : ℝ) ∧ (d : ℝ) ≤ T)
    (hX : 0 < X) (hL : 0 < L) (hT : 0 < T)
    (hR : ∀ d ∈ D, 0 ≤ R d)
    (hTotal : ∑ d ∈ D, R d ≤ C * X / L ^ 9) :
    ((D.filter fun (d : ℕ) => X / ((d : ℝ) * L ^ 4) < R d).card : ℝ) ≤ C * T / L ^ 5 := by
  classical
  let B := D.filter fun (d : ℕ) => X / ((d : ℝ) * L ^ 4) < R d
  change (B.card : ℝ) ≤ _
  have hstep (d : ℕ) (hd : d ∈ B) : X / (T * L ^ 4) ≤ R d := by
    have hm := Finset.mem_filter.mp hd
    have hdt := hD d hm.1
    have hp : 0 < (d : ℝ) * L ^ 4 := mul_pos hdt.1 (pow_pos hL _)
    exact (div_le_div_of_nonneg_left hX.le hp
      (mul_le_mul_of_nonneg_right hdt.2 (pow_nonneg hL.le _))).trans hm.2.le
  have hs : (B.card : ℝ) * (X / (T * L ^ 4)) ≤ C * X / L ^ 9 := by
    calc
      _ = ∑ _d ∈ B, X / (T * L ^ 4) := by simp [nsmul_eq_mul]
      _ ≤ ∑ d ∈ B, R d := Finset.sum_le_sum hstep
      _ ≤ ∑ d ∈ D, R d := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun d hd _ => hR d hd)
      _ ≤ _ := hTotal
  have hz : 0 < X / (T * L ^ 4) := div_pos hX (mul_pos hT (pow_pos hL _))
  have ht := (le_div_iff₀ hz).2 hs
  calc
    (B.card : ℝ) ≤ (C * X / L ^ 9) / (X / (T * L ^ 4)) := ht
    _ = C * T / L ^ 5 := by
      field_simp [hL.ne', hX.ne', hT.ne']

/-- Natural-number product cutoff used before exceptional moduli are counted. -/
theorem product_pow_cutoff {N d k j : ℕ} (h : d ^ j * k ^ j ≤ N) :
    (d * k) ^ j ≤ N := by
  simpa [mul_pow] using h

/-- Every positive modulus `m` has at most one factor pair for each of its divisors.
Grouping the double sum avoids charging for a second copy of the number of moduli. -/
theorem regroup_modulus_errors (T D : ℕ) (W E : ℕ → ℝ)
    (hE : ∀ m, 0 ≤ E m) (hW0 : ∀ m, 0 ≤ W m) (hW : ∀ k m, 0 < m → k ∣ m → W k ≤ W m) :
    (∑ d ∈ Icc 1 T, ∑ k ∈ Icc 1 D, W k * E (d * k)) ≤
      ∑ m ∈ Icc 1 (T * D), (m.divisors.card : ℝ) * (W m * E m) := by
  classical
  let S := (Icc 1 T).product (Icc 1 D)
  let g : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hmaps : ∀ p ∈ S, g p ∈ Icc 1 (T * D) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h₁, h₂⟩
    rw [Finset.mem_Icc] at h₁ h₂ ⊢
    exact ⟨Nat.mul_pos h₁.1 h₂.1, Nat.mul_le_mul h₁.2 h₂.2⟩
  calc
    _ = ∑ p ∈ S, W p.2 * E (g p) :=
        (Finset.sum_product' (Icc 1 T) (Icc 1 D) (fun d k => W k * E (d * k))).symm
    _ = ∑ m ∈ Icc 1 (T * D),
          ∑ p ∈ S.filter (fun p => g p = m), W p.2 * E (g p) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      have hmn : m ≠ 0 := hm_pos.ne'
      have hcard : (S.filter (fun p => g p = m)).card ≤ m.divisors.card := by
        have hsub : S.filter (fun p => g p = m) ⊆ m.divisorsAntidiagonal := by
          intro p hp
          exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hp).2, hmn⟩
        simpa [← Nat.map_div_right_divisors] using Finset.card_le_card hsub
      have hnonneg : 0 ≤ W m * E m := mul_nonneg (hW0 m) (hE m)
      calc
        _ ≤ ∑ _p ∈ S.filter (fun p => g p = m), W m * E m := by
          apply Finset.sum_le_sum
          intro p hp
          have he := (Finset.mem_filter.mp hp).2
          have hdiv : p.2 ∣ m := he ▸ dvd_mul_left p.2 p.1
          rw [he]
          exact mul_le_mul_of_nonneg_right (hW _ _ hm_pos hdiv) (hE _)
        _ = ((S.filter (fun p => g p = m)).card : ℝ) * (W m * E m) := by
          simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnonneg

private theorem coprime_of_modEq_left {a b n : ℕ} (h : a ≡ b [MOD n])
    (hb : Nat.Coprime b n) : Nat.Coprime a n := by
  change a % n = b % n at h
  change a.gcd n = 1
  rw [Nat.gcd_comm a n, Nat.gcd_rec n a, h, ← Nat.gcd_rec n b, Nat.gcd_comm n b]
  exact hb

/-- Single reduced residue for two moduli, with uniqueness modulo the product. -/
theorem reduced_crt {d k a b : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : Nat.Coprime d k)
    (ha : Nat.Coprime a d) (hb : Nat.Coprime b k) :
    ∃ c < d * k, Nat.Coprime c (d * k) ∧
      ∀ x : ℕ, (x ≡ a [MOD d]) ∧ (x ≡ b [MOD k]) ↔ (x ≡ c [MOD d * k]) := by
  let C := Nat.chineseRemainder hdk a b
  refine ⟨C, Nat.chineseRemainder_lt_mul hdk a b hd.ne' hk.ne', ?_, ?_⟩
  · exact (coprime_of_modEq_left C.prop.1 ha).mul_right (coprime_of_modEq_left C.prop.2 hb)
  · intro x
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Nat.chineseRemainder_modEq_unique hdk h₁ h₂
    · intro h
      obtain ⟨h₁, h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hdk).mpr h
      exact ⟨h₁.trans C.prop.1, h₂.trans C.prop.2⟩

/-- For an invertible residue class modulo `d` and a square with coprime base `r`,
there is at most one hit per block of size `d * r^2`. -/
theorem square_hits_le (N d a r : ℕ) (hcr : Nat.Coprime d r) :
    (((Finset.range (N + 1)).filter
      (fun m => (m ≡ a [MOD d]) ∧ r ^ 2 ∣ m)).card) ≤ N / (d * r ^ 2) + 1 := by
  classical
  let S := (Finset.range (N + 1)).filter (fun m => (m ≡ a [MOD d]) ∧ r ^ 2 ∣ m)
  let m₀ := d * r ^ 2
  have hcr₂ := (Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ)) d r).2 hcr
  have hcard : S.card ≤ (Finset.range (N / m₀ + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x / m₀)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).1
      have hn : x ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn))
    · intro x hx y hy hxy
      change x / m₀ = y / m₀ at hxy
      obtain ⟨_, hxa, hrx⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hya, hry⟩ := Finset.mem_filter.mp hy
      have hxy₁ : x ≡ y [MOD d] := hxa.trans hya.symm
      have hxy₂ : x ≡ y [MOD r ^ 2] :=
        (Nat.modEq_zero_iff_dvd.mpr hrx).trans (Nat.modEq_zero_iff_dvd.mpr hry).symm
      have hmod : Nat.mod x m₀ = Nat.mod y m₀ :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcr₂).mp ⟨hxy₁, hxy₂⟩
      calc
        x = Nat.mod x m₀ + m₀ * (x / m₀) := (Nat.mod_add_div x m₀).symm
        _ = Nat.mod y m₀ + m₀ * (y / m₀) := by rw [hmod, hxy]
        _ = y := Nat.mod_add_div y m₀
  simpa [S, m₀] using hcard

/-! ### 2. Divisor and totient helper lemmas for Tracks 1 and 4 -/

theorem divisors_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_image₂_le _ _ _

theorem divisors_card_le_of_dvd {k m : ℕ} (hkm : k ∣ m) (hm : m ≠ 0) :
    k.divisors.card ≤ m.divisors.card :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hm hkm)

/-- Specialization of `regroup_modulus_errors` to divisor-power weights `τ(k)^j`. -/
theorem regroup_modulus_errors_tau (T D j : ℕ) (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m) :
    (∑ d ∈ Icc 1 T, ∑ k ∈ Icc 1 D, ((k.divisors.card : ℝ) ^ j) * E (d * k)) ≤
      ∑ m ∈ Icc 1 (T * D), ((m.divisors.card : ℝ) ^ (j + 1)) * E m := by
  have h := regroup_modulus_errors T D (fun k => (k.divisors.card : ℝ) ^ j) E hE
    (fun m => by positivity)
    (fun k m hm hkm => by
      have hc : (k.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast divisors_card_le_of_dvd hkm hm.ne'
      exact pow_le_pow_left₀ (by positivity) hc j)
  refine h.trans_eq ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_succ']
  ring

private lemma sum_le_sum_of_maps_inj {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (e : α → β)
    (hmaps : ∀ a ∈ s, e a ∈ t) (hinj : Set.InjOn e (s : Set α))
    (hg_nn : ∀ b ∈ t, 0 ≤ g b) (hle : ∀ a ∈ s, f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a
      ≤ ∑ a ∈ s, g (e a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image e, g b := (Finset.sum_image hinj).symm
    _ ≤ ∑ b ∈ t, g b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun b hb _ => hg_nn b hb)

theorem totient_cast_eq_mul_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hfac := Nat.totient_eq_prod_factorization hn
  have hself := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at hfac hself
  have hcast_tot : (n.totient : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p - 1) * ((p : ℝ) - 1)) := by
    rw [hfac, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]
  have hcast_n : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← hself]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
  rw [hcast_tot, hcast_n, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpP.ne_zero
  have hk1 : 1 ≤ n.factorization p := by
    have hmem : p ∈ n.factorization.support := (Nat.support_factorization n).symm ▸ hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  have hpow : (p : ℝ) ^ (n.factorization p) = (p : ℝ) ^ (n.factorization p - 1) * (p : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
  rw [hpow]
  field_simp

theorem totient_mul_ge (a b : ℕ) : a.totient * b.totient ≤ (a * b).totient := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  suffices hR : ((a.totient * b.totient : ℕ) : ℝ) ≤ ((a * b).totient : ℝ) by
    exact_mod_cast hR
  rw [Nat.cast_mul, totient_cast_eq_mul_prod_primeFactors ha,
    totient_cast_eq_mul_prod_primeFactors hb, totient_cast_eq_mul_prod_primeFactors hab,
    Nat.cast_mul, Nat.primeFactors_mul ha hb]
  let f : ℕ → ℝ := fun p => 1 - 1 / (p : ℝ)
  have hf : ∀ p ∈ a.primeFactors ∩ b.primeFactors, 0 ≤ f p ∧ f p ≤ 1 := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hinv : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hnn : 0 ≤ 1 / (p : ℝ) := by positivity
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have hmul : (∏ p ∈ a.primeFactors ∪ b.primeFactors, f p) *
      (∏ p ∈ a.primeFactors ∩ b.primeFactors, f p) =
      (∏ p ∈ a.primeFactors, f p) * (∏ p ∈ b.primeFactors, f p) :=
    Finset.prod_union_inter
  have hinter_le1 : ∏ p ∈ a.primeFactors ∩ b.primeFactors, f p ≤ 1 := by
    calc ∏ p ∈ a.primeFactors ∩ b.primeFactors, f p
        ≤ ∏ _p ∈ a.primeFactors ∩ b.primeFactors, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun p hp => (hf p hp).1) (fun p hp => (hf p hp).2)
      _ = 1 := Finset.prod_const_one
  have hunion_nn : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, f p := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hpP : p.Prime := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact Nat.prime_of_mem_primeFactors h1
      · exact Nat.prime_of_mem_primeFactors h2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hinv : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    dsimp [f]
    linarith
  have hprod_le : (∏ p ∈ a.primeFactors, f p) * (∏ p ∈ b.primeFactors, f p) ≤
      ∏ p ∈ a.primeFactors ∪ b.primeFactors, f p := by
    rw [← hmul]
    calc (∏ p ∈ a.primeFactors ∪ b.primeFactors, f p) * (∏ p ∈ a.primeFactors ∩ b.primeFactors, f p)
        ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, f p) * 1 :=
          mul_le_mul_of_nonneg_left hinter_le1 hunion_nn
      _ = ∏ p ∈ a.primeFactors ∪ b.primeFactors, f p := mul_one _
  have hab_nn : (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by positivity
  calc (a : ℝ) * (∏ p ∈ a.primeFactors, f p) * ((b : ℝ) * ∏ p ∈ b.primeFactors, f p)
      = (a : ℝ) * (b : ℝ) * ((∏ p ∈ a.primeFactors, f p) * (∏ p ∈ b.primeFactors, f p)) := by ring
    _ ≤ (a : ℝ) * (b : ℝ) * ∏ p ∈ a.primeFactors ∪ b.primeFactors, f p :=
        mul_le_mul_of_nonneg_left hprod_le hab_nn

/-! ### 3. Harmonic sum, divisor moments, totient sums, and divisor rpow bound -/

theorem sum_inv_nat_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp only [mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog_step : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
      linarith
    push_cast
    linarith

theorem sum_divisors_pow_div_le (j N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ j) / (n : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ (2 ^ j) := by
  induction j with
  | zero =>
    simpa using sum_inv_nat_le_one_add_log N hN
  | succ j ih =>
    let S := (Icc 1 N).product (Icc 1 N)
    let f : ℕ → ℝ := fun n => ((n.divisors.card : ℝ) ^ j) / (n : ℝ)
    have hstep : ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ (j + 1)) / (n : ℝ) ≤
        (∑ d ∈ Icc 1 N, f d) * (∑ m ∈ Icc 1 N, f m) := by
      have hrewrite : ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ (j + 1)) / (n : ℝ) =
          ∑ n ∈ Icc 1 N, ∑ _d ∈ n.divisors, f n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [f, Finset.sum_const, nsmul_eq_mul, pow_succ']
        ring
      have hsig : (∑ n ∈ Icc 1 N, ∑ _d ∈ n.divisors, f n) =
          ∑ p ∈ (Icc 1 N).sigma Nat.divisors, f p.1 :=
        Finset.sum_sigma' (Icc 1 N) Nat.divisors (fun n _ => f n)
      rw [hrewrite, hsig]
      have hle_sigma :
          ∑ p ∈ (Icc 1 N).sigma Nat.divisors, f p.1 ≤
            ∑ p ∈ (Icc 1 N).sigma Nat.divisors, f p.2 * f (p.1 / p.2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
        have hdm : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        have htau : (p.1.divisors.card : ℝ) ≤ (p.2.divisors.card : ℝ) * ((p.1 / p.2).divisors.card : ℝ) := by
          have := divisors_card_mul_le p.2 (p.1 / p.2)
          rw [hdm] at this
          exact_mod_cast this
        have hpow : (p.1.divisors.card : ℝ) ^ j ≤
            (p.2.divisors.card : ℝ) ^ j * ((p.1 / p.2).divisors.card : ℝ) ^ j := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) htau j
        have hden : (p.1 : ℝ) = (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) := by exact_mod_cast hdm.symm
        dsimp [f]
        rw [hden, div_mul_div_comm]
        have hden_pos : 0 < (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) := by
          rw [← hden]
          have : 1 ≤ p.1 := (Finset.mem_Icc.mp hn).1
          positivity
        exact div_le_div_of_nonneg_right hpow hden_pos.le
      refine hle_sigma.trans ?_
      have hprod_eq : (∑ d ∈ Icc 1 N, f d) * (∑ m ∈ Icc 1 N, f m) =
          ∑ q ∈ S, f q.1 * f q.2 := by
        rw [Finset.sum_mul_sum]
        exact (Finset.sum_product' (Icc 1 N) (Icc 1 N) (fun d m => f d * f m)).symm
      rw [hprod_eq]
      refine sum_le_sum_of_maps_inj (fun p => (p.2, p.1 / p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
        have hn1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hn).1
        have hnN : p.1 ≤ N := (Finset.mem_Icc.mp hn).2
        have hdvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors hd
        have hdpos : 0 < p.2 := Nat.pos_of_mem_divisors hd
        have hqpos : 0 < p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
        have hdle : p.2 ≤ N := le_trans (Nat.le_of_dvd (by omega) hdvd) hnN
        have hqle : p.1 / p.2 ≤ N := le_trans (Nat.div_le_self p.1 p.2) hnN
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩, Finset.mem_Icc.mpr ⟨hqpos, hqle⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, hd₁⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, hd₂⟩
        have h2 : p₁.2 = p₂.2 := congrArg Prod.fst heq
        have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
        have h1 : p₁.1 = p₂.1 := by
          rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁),
              ← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂), hq, h2]
        cases p₁; cases p₂
        dsimp at h1 h2
        subst h1; subst h2; rfl
      · intro q _
        exact mul_nonneg (by dsimp [f]; positivity) (by dsimp [f]; positivity)
      · intro p _
        exact le_rfl
    have hnn : 0 ≤ ∑ n ∈ Icc 1 N, f n := Finset.sum_nonneg fun n _ => by dsimp [f]; positivity
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Real.log_nonneg this]
    calc ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ (j + 1)) / (n : ℝ)
        ≤ (∑ d ∈ Icc 1 N, f d) * (∑ m ∈ Icc 1 N, f m) := hstep
      _ ≤ (1 + Real.log (N : ℝ)) ^ (2 ^ j) * (1 + Real.log (N : ℝ)) ^ (2 ^ j) :=
          mul_le_mul ih ih hnn (pow_nonneg hlog_nn _)
      _ = (1 + Real.log (N : ℝ)) ^ (2 ^ (j + 1)) := by
          rw [← pow_add, pow_succ, mul_two]

private lemma telescope_one_sub_inv_sq_em (M : ℕ) (hM : 1 ≤ M) :
    ∏ j ∈ Icc 2 M, (1 - 1 / (j : ℝ) ^ 2) = ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 2 k := by simp only [mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.prod_insert hnot, ih]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma primeFactors_prod_eq_self {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
    rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hs_ne,
      hp.primeFactors, ih hs, Finset.insert_eq]

private lemma prod_dvd_of_subset_primeFactors {q : ℕ} {S : Finset ℕ}
    (hS : S ⊆ q.primeFactors) : (∏ p ∈ S, p) ∣ q := by
  have h1 : (∏ p ∈ S, p) ∣ ∏ p ∈ q.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset S q.primeFactors id hS
  exact h1.trans (Nat.prod_primeFactors_dvd q)

theorem div_totient_le_two_mul_one_add_log (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (q.totient : ℝ) ≤ 2 * (1 + Real.log (q : ℝ)) := by
  have hq0 : q ≠ 0 := by omega
  have htot := totient_cast_eq_mul_prod_primeFactors hq0
  have hprod_pos : 0 < ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hlt : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hq_pos : (0 : ℝ) < q := by positivity
  have hratio : (q : ℝ) / (q.totient : ℝ) =
      (∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))) *
      (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹ := by
    rw [htot, div_mul_eq_div_div, div_self hq_pos.ne', one_div, ← Finset.prod_inv_distrib,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp1' : (p : ℝ) + 1 ≠ 0 := by linarith
    have hp2_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hp0, hp1, hp1', hp2_ne]
    ring
  rw [hratio]
  have hfirst : ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ)) ≤ 1 + Real.log (q : ℝ) := by
    rw [Finset.prod_one_add]
    have hsum_le : ∑ S ∈ q.primeFactors.powerset, ∏ p ∈ S, (1 / (p : ℝ)) ≤
        ∑ n ∈ Icc 1 q, (1 : ℝ) / (n : ℝ) := by
      refine sum_le_sum_of_maps_inj (fun S => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
      · intro S hS
        have hsub : S ⊆ q.primeFactors := Finset.mem_powerset.mp hS
        have hdvd := prod_dvd_of_subset_primeFactors hsub
        have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp =>
          (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_of_dvd (by omega) hdvd⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : ∀ p ∈ S₁, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hp)
        have h2 : ∀ p ∈ S₂, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hp)
        dsimp only at heq
        rw [← primeFactors_prod_eq_self h1, ← primeFactors_prod_eq_self h2, heq]
      · intro n _; positivity
      · intro S _
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
    exact hsum_le.trans (sum_inv_nat_le_one_add_log q hq)
  have hsecond : (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹ ≤ 2 := by
    let M := max 2 q
    have hsub : q.primeFactors ⊆ Icc 2 M := by
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hple : p ≤ q := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_Icc.mpr ⟨hpP.two_le, le_trans hple (le_max_right 2 q)⟩
    have hprod_ge : (1 / 2 : ℝ) ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
      have hle_p : ∏ j ∈ Icc 2 M, (1 - 1 / (j : ℝ) ^ 2) ≤
          ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
        rw [← Finset.prod_sdiff hsub]
        have hle1 : ∏ j ∈ Icc 2 M \ q.primeFactors, (1 - 1 / (j : ℝ) ^ 2) ≤ 1 := by
          calc ∏ j ∈ Icc 2 M \ q.primeFactors, (1 - 1 / (j : ℝ) ^ 2)
              ≤ ∏ _j ∈ Icc 2 M \ q.primeFactors, (1 : ℝ) := by
                refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j _ => ?_)
                · have hj2 : (2 : ℝ) ≤ j := by
                    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1
                  have hdiv : 1 / (j : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
                  linarith
                · have : (0 : ℝ) ≤ 1 / (j : ℝ) ^ 2 := by positivity
                  linarith
            _ = 1 := Finset.prod_const_one
        have hnn : 0 ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
          refine Finset.prod_nonneg fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hdiv : 1 / (p : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
          linarith
        calc (∏ j ∈ Icc 2 M \ q.primeFactors, (1 - 1 / (j : ℝ) ^ 2)) *
              ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)
            ≤ 1 * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hle1 hnn
          _ = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := one_mul _
      have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (le_max_left 2 q)
      rw [telescope_one_sub_inv_sq_em M hM1] at hle_p
      have hhalf : (1 / 2 : ℝ) ≤ ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
        have hMpos : (0 : ℝ) < M := by positivity
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      exact hhalf.trans hle_p
    have hpos2 : 0 < ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := lt_of_lt_of_le (by norm_num) hprod_ge
    rw [inv_le_comm₀ hpos2 (by norm_num)]
    linarith
  have h1nn : 0 ≤ ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have h2nn : 0 ≤ (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹ := by
    refine inv_nonneg.mpr (Finset.prod_nonneg fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hdiv : 1 / (p : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  calc (∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))) * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹
      ≤ (1 + Real.log (q : ℝ)) * 2 := mul_le_mul hfirst hsecond h2nn (by linarith [hfirst, h1nn])
    _ = 2 * (1 + Real.log (q : ℝ)) := mul_comm _ _

theorem sum_divisors_pow_div_totient_le (j N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ j) / (n.totient : ℝ) ≤
      2 * (1 + Real.log (N : ℝ)) ^ (2 ^ j + 1) := by
  have hterm : ∀ n ∈ Icc 1 N,
      ((n.divisors.card : ℝ) ^ j) / (n.totient : ℝ) ≤
        2 * (1 + Real.log (N : ℝ)) * (((n.divisors.card : ℝ) ^ j) / (n : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have htot := div_totient_le_two_mul_one_add_log n hn1
    have hlog : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hnN)
    have hle : (n : ℝ) / (n.totient : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ ((n.divisors.card : ℝ) ^ j) / (n : ℝ) by positivity)
    have hsimp : ((n : ℝ) / (n.totient : ℝ)) * (((n.divisors.card : ℝ) ^ j) / (n : ℝ)) =
        ((n.divisors.card : ℝ) ^ j) / (n.totient : ℝ) := by
      field_simp
    rwa [hsimp] at hmul
  calc ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ j) / (n.totient : ℝ)
      ≤ ∑ n ∈ Icc 1 N, 2 * (1 + Real.log (N : ℝ)) * (((n.divisors.card : ℝ) ^ j) / (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * (1 + Real.log (N : ℝ)) * ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ j) / (n : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ (2 ^ j) := by
        have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith [Real.log_nonneg this]
        exact mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le j N hN) (by positivity)
    _ = 2 * (1 + Real.log (N : ℝ)) ^ (2 ^ j + 1) := by
        rw [pow_succ']
        ring

private lemma telescope_inv_mul_pred (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Icc 2 M, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 2 k := by simp only [mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring]
    field_simp
    ring

private lemma prod_totient_of_prime_finset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hs q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp hqp).mpr hne
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs]

/-- Sharp `O(1 + log Y)` bound for `∑_{q ≤ Y} 1 / φ(q)`. -/
theorem sum_inv_totient_le (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ q ∈ Icc 1 Y, (1 : ℝ) / (q.totient : ℝ) ≤ Real.exp 1 * (1 + Real.log (Y : ℝ)) := by
  let P : Finset ℕ := (Icc 2 Y).filter Nat.Prime
  have hterm : ∀ q ∈ Icc 1 Y,
      (1 : ℝ) / (q.totient : ℝ) =
        ∑ S ∈ q.primeFactors.powerset,
          (1 : ℝ) / ((q : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) := by
    intro q hq
    have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
    have hq_pos : (0 : ℝ) < q := by positivity
    have htot := totient_cast_eq_mul_prod_primeFactors hq0
    have hratio : (q : ℝ) / (q.totient : ℝ) =
        ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
      rw [htot, div_mul_eq_div_div, div_self hq_pos.ne', one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hdiv : (1 : ℝ) / (q.totient : ℝ) =
        (1 / (q : ℝ)) * ∑ S ∈ q.primeFactors.powerset, ∏ p ∈ S, (1 / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_one_add, ← hratio]
      field_simp
    rw [hdiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSp : ∀ p ∈ S, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
    have hpt : (((∏ p ∈ S, p).totient : ℕ) : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
      rw [prod_totient_of_prime_finset hSp, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (hSp p hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hpt, Finset.prod_div_distrib, Finset.prod_const_one]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsig :
      (∑ q ∈ Icc 1 Y, ∑ S ∈ q.primeFactors.powerset,
          (1 : ℝ) / ((q : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ))) =
      ∑ x ∈ (Icc 1 Y).sigma (fun q => q.primeFactors.powerset),
          (1 : ℝ) / ((x.1 : ℝ) * (((∏ p ∈ x.2, p).totient : ℕ) : ℝ)) :=
    Finset.sum_sigma' (Icc 1 Y) (fun q => q.primeFactors.powerset)
      (fun q S => (1 : ℝ) / ((q : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)))
  rw [hsig]
  let T := P.powerset.product (Icc 1 Y)
  have hle_prod :
      ∑ x ∈ (Icc 1 Y).sigma (fun q => q.primeFactors.powerset),
          (1 : ℝ) / ((x.1 : ℝ) * (((∏ p ∈ x.2, p).totient : ℕ) : ℝ)) ≤
        ∑ y ∈ T, (1 : ℝ) / ((((∏ p ∈ y.1, p : ℕ) : ℝ) * (((∏ p ∈ y.1, p).totient : ℕ) : ℝ)) * (y.2 : ℝ)) := by
    refine sum_le_sum_of_maps_inj (fun x => (x.2, x.1 / ∏ p ∈ x.2, p)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hq, hS⟩
      have hq1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hq).1
      have hqY : x.1 ≤ Y := (Finset.mem_Icc.mp hq).2
      have hsub : x.2 ⊆ x.1.primeFactors := Finset.mem_powerset.mp hS
      have hSP : x.2 ⊆ P := by
        intro p hp
        have hpP := Nat.prime_of_mem_primeFactors (hsub hp)
        have hple : p ≤ Y := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors (hsub hp))) hqY
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, hple⟩, hpP⟩
      have hdvd := prod_dvd_of_subset_primeFactors hsub
      have hdpos : 0 < ∏ p ∈ x.2, p := Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors (hsub hp)).pos
      have hmpos : 0 < x.1 / ∏ p ∈ x.2, p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
      have hmY : x.1 / ∏ p ∈ x.2, p ≤ Y := le_trans (Nat.div_le_self _ _) hqY
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hSP, Finset.mem_Icc.mpr ⟨hmpos, hmY⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_sigma.mp hx₁ with ⟨_, hS₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨_, hS₂⟩
      have h2 : x₁.2 = x₂.2 := congrArg Prod.fst heq
      have hm : x₁.1 / ∏ p ∈ x₁.2, p = x₂.1 / ∏ p ∈ x₂.2, p := congrArg Prod.snd heq
      have hd₁ := prod_dvd_of_subset_primeFactors (Finset.mem_powerset.mp hS₁)
      have hd₂ := prod_dvd_of_subset_primeFactors (Finset.mem_powerset.mp hS₂)
      have h1 : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hm, h2]
      cases x₁; cases x₂
      dsimp at h1 h2
      subst h1; subst h2; rfl
    · intro y _; positivity
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hS⟩
      have hdvd := prod_dvd_of_subset_primeFactors (Finset.mem_powerset.mp hS)
      have hmul : ((∏ p ∈ x.2, p : ℕ) : ℝ) * ((x.1 / ∏ p ∈ x.2, p : ℕ) : ℝ) = (x.1 : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      apply le_of_eq
      rw [← hmul]
      ring
  refine hle_prod.trans ?_
  have hfactor :
      ∑ y ∈ T, (1 : ℝ) / ((((∏ p ∈ y.1, p : ℕ) : ℝ) * (((∏ p ∈ y.1, p).totient : ℕ) : ℝ)) * (y.2 : ℝ)) =
      (∑ S ∈ P.powerset, (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ))) *
      (∑ m ∈ Icc 1 Y, (1 : ℝ) / (m : ℝ)) := by
    dsimp only [T]
    have hsp := Finset.sum_product' P.powerset (Icc 1 Y)
      (fun S m => (1 : ℝ) / ((((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * (m : ℝ)))
    rw [show P.powerset.product (Icc 1 Y) = P.powerset ×ˢ Icc 1 Y from rfl, hsp]
    calc ∑ S ∈ P.powerset, ∑ m ∈ Icc 1 Y,
            (1 : ℝ) / ((((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * (m : ℝ))
        = ∑ S ∈ P.powerset,
            ((1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ))) *
              ∑ m ∈ Icc 1 Y, (1 : ℝ) / (m : ℝ) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [hfactor]
  have hP_sum : ∑ S ∈ P.powerset,
      (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) ≤ Real.exp 1 := by
    have hprod_eq : ∑ S ∈ P.powerset,
        (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) =
        ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSp : ∀ p ∈ S, p.Prime := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2
      rw [prod_totient_of_prime_finset hSp, Nat.cast_prod, Nat.cast_prod,
        ← Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const_one]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (hSp p hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hprod_eq]
    have hle_exp : ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
        ∏ p ∈ P, Real.exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
          positivity
        linarith
      · linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))]
    refine hle_exp.trans ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsub : P ⊆ Icc 2 (max 2 Y) := by
      intro p hp
      have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨hIcc.1, le_trans hIcc.2 (le_max_right 2 Y)⟩
    have hsum_sub : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ n ∈ Icc 2 (max 2 Y), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      positivity
    refine hsum_sub.trans ?_
    rw [telescope_inv_mul_pred (max 2 Y) (le_trans (by decide : 1 ≤ 2) (le_max_left 2 Y))]
    have : (0 : ℝ) ≤ 1 / ((max 2 Y : ℕ) : ℝ) := by positivity
    linarith
  have hm_nn : 0 ≤ ∑ m ∈ Icc 1 Y, (1 : ℝ) / (m : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  exact mul_le_mul hP_sum (sum_inv_nat_le_one_add_log Y hY) hm_nn (Real.exp_pos 1).le

/-- Convenient `∑_{k ≤ D} 1 / φ(d * k) ≤ exp 1 * (1 + log D) / φ(d)` bound. -/
theorem sum_inv_totient_mul_le (d D : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) :
    ∑ k ∈ Icc 1 D, (1 : ℝ) / ((d * k).totient : ℝ) ≤
      Real.exp 1 * (1 + Real.log (D : ℝ)) / (d.totient : ℝ) := by
  have hd_pos : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hterm : ∀ k ∈ Icc 1 D,
      (1 : ℝ) / ((d * k).totient : ℝ) ≤ (1 / (d.totient : ℝ)) * (1 / (k.totient : ℝ)) := by
    intro k hk
    have hk_pos : 0 < (k.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    have hge : (d.totient : ℝ) * (k.totient : ℝ) ≤ ((d * k).totient : ℝ) := by
      exact_mod_cast totient_mul_ge d k
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos hd_pos hk_pos) hge
  calc ∑ k ∈ Icc 1 D, (1 : ℝ) / ((d * k).totient : ℝ)
      ≤ ∑ k ∈ Icc 1 D, (1 / (d.totient : ℝ)) * (1 / (k.totient : ℝ)) := Finset.sum_le_sum hterm
    _ = (1 / (d.totient : ℝ)) * ∑ k ∈ Icc 1 D, (1 : ℝ) / (k.totient : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (d.totient : ℝ)) * (Real.exp 1 * (1 + Real.log (D : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_inv_totient_le D hD) (by positivity)
    _ = Real.exp 1 * (1 + Real.log (D : ℝ)) / (d.totient : ℝ) := by ring

private lemma finset_prod_rpow_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (δ : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ δ = ∏ i ∈ s, (f i) ^ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma divisors_card_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let r : ℝ := (2 : ℝ) ^ δ
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hδ
  have hr_sub : 0 < r - 1 := by linarith
  let M : ℝ := 1 + 1 / (r - 1)
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 1 / (r - 1) := by positivity
    dsimp [M]
    linarith
  have hM_bound : ∀ e : ℕ, (e : ℝ) + 1 ≤ M * r ^ e := by
    intro e
    have hbern : 1 + (e : ℝ) * (r - 1) ≤ r ^ e := by
      have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) e
      simpa [add_sub_cancel] using h
    have hmul : (e : ℝ) + 1 ≤ M * (1 + (e : ℝ) * (r - 1)) := by
      have h1 : M * (1 + (e : ℝ) * (r - 1)) = 1 + 1 / (r - 1) + (e : ℝ) * (r - 1) + (e : ℝ) := by
        dsimp [M]
        field_simp
        ring
      have h2 : 0 ≤ 1 / (r - 1) + (e : ℝ) * (r - 1) := by positivity
      linarith
    exact hmul.trans (mul_le_mul_of_nonneg_left hbern (by linarith))
  let P : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ))
  refine ⟨M ^ P, by positivity, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
  have hself : (n : ℝ) ^ δ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    have h1 := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      conv_lhs => rw [← h1]
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
    rw [hcast, finset_prod_rpow_aux _ _ _ (fun p _ => by positivity)]
  rw [hcard, hself]
  let S_small := n.primeFactors.filter (fun p => p < P)
  let S_big := n.primeFactors.filter (fun p => ¬ p < P)
  have hsplit_lhs : ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) =
      (∏ p ∈ S_small, ((n.factorization p : ℝ) + 1)) *
      (∏ p ∈ S_big, ((n.factorization p : ℝ) + 1)) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hsplit_rhs : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ =
      (∏ p ∈ S_small, ((p : ℝ) ^ (n.factorization p)) ^ δ) *
      (∏ p ∈ S_big, ((p : ℝ) ^ (n.factorization p)) ^ δ) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit_lhs, hsplit_rhs]
  have hsmall_le : ∏ p ∈ S_small, ((n.factorization p : ℝ) + 1) ≤
      M ^ P * ∏ p ∈ S_small, ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    have h1 : ∏ p ∈ S_small, ((n.factorization p : ℝ) + 1) ≤
        ∏ p ∈ S_small, (M * ((p : ℝ) ^ (n.factorization p)) ^ δ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have hrp : r ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
      have hrpe : r ^ (n.factorization p) ≤ ((p : ℝ) ^ (n.factorization p)) ^ δ := by
        calc r ^ (n.factorization p)
            ≤ ((p : ℝ) ^ δ) ^ (n.factorization p) := pow_le_pow_left₀ (by positivity) hrp _
          _ = ((p : ℝ) ^ (n.factorization p)) ^ δ := by
              rw [← Real.rpow_natCast ((p : ℝ) ^ δ), ← Real.rpow_mul (by linarith), mul_comm,
                Real.rpow_mul (by linarith), Real.rpow_natCast]
      exact (hM_bound (n.factorization p)).trans (mul_le_mul_of_nonneg_left hrpe (by linarith))
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have hcard_le : S_small.card ≤ P := by
      have hsub : S_small ⊆ Finset.range P := fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans (by simp)
    have hMpow : M ^ S_small.card ≤ M ^ P := pow_le_pow_right₀ hM1 hcard_le
    exact h1.trans (mul_le_mul_of_nonneg_right hMpow (Finset.prod_nonneg fun _ _ => by positivity))
  have hbig_le : ∏ p ∈ S_big, ((n.factorization p : ℝ) + 1) ≤
      ∏ p ∈ S_big, ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
    have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_ge : P ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have hceil : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hp_ge)
      have h := Real.rpow_le_rpow (by positivity) hceil hδ.le
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at h
      exact h
    have he2 : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ (n.factorization p) := by
      have hnat : n.factorization p + 1 ≤ 2 ^ (n.factorization p) := by
        induction (n.factorization p) with
        | zero => simp
        | succ k ih =>
          rw [pow_succ]
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          omega
      exact_mod_cast hnat
    have h2p : (2 : ℝ) ^ (n.factorization p) ≤ ((p : ℝ) ^ (n.factorization p)) ^ δ := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
      calc (2 : ℝ) ^ (n.factorization p)
          ≤ ((p : ℝ) ^ δ) ^ (n.factorization p) := pow_le_pow_left₀ (by norm_num) h2le _
        _ = ((p : ℝ) ^ (n.factorization p)) ^ δ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm,
              Real.rpow_mul hp0, Real.rpow_natCast]
    exact he2.trans h2p
  have hnn1 : 0 ≤ ∏ p ∈ S_big, ((n.factorization p : ℝ) + 1) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hnn2 : 0 ≤ M ^ P * ∏ p ∈ S_small, ((p : ℝ) ^ (n.factorization p)) ^ δ :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  calc (∏ p ∈ S_small, ((n.factorization p : ℝ) + 1)) * (∏ p ∈ S_big, ((n.factorization p : ℝ) + 1))
      ≤ (M ^ P * ∏ p ∈ S_small, ((p : ℝ) ^ (n.factorization p)) ^ δ) *
          (∏ p ∈ S_big, ((p : ℝ) ^ (n.factorization p)) ^ δ) :=
        mul_le_mul hsmall_le hbig_le hnn1 hnn2
    _ = M ^ P * ((∏ p ∈ S_small, ((p : ℝ) ^ (n.factorization p)) ^ δ) *
          (∏ p ∈ S_big, ((p : ℝ) ^ (n.factorization p)) ^ δ)) := by ring

/-- Divisor power bound `τ(n)^j ≪_{j, ε} n^ε` for all `j : ℕ` and `ε > 0`. -/
theorem divisors_card_pow_le_rpow (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ j) ≤ C * (n : ℝ) ^ ε := by
  rcases eq_or_ne j 0 with rfl | hj
  · refine ⟨1, zero_lt_one, fun n hn => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) hε.le
  · have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    obtain ⟨C₁, hC₁, hbd⟩ := divisors_card_le_rpow (div_pos hε hj_pos)
    refine ⟨C₁ ^ j, pow_pos hC₁ j, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    calc ((n.divisors.card : ℝ) ^ j)
        ≤ (C₁ * (n : ℝ) ^ (ε / (j : ℝ))) ^ j := pow_le_pow_left₀ (by positivity) (hbd n hn) j
      _ = C₁ ^ j * ((n : ℝ) ^ (ε / (j : ℝ))) ^ j := mul_pow _ _ _
      _ = C₁ ^ j * (n : ℝ) ^ ε := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (ε / (j : ℝ))) j, ← Real.rpow_mul hn_pos.le,
            div_mul_cancel₀ _ hj_pos.ne']

end ExceptionalModuli
