import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SwitchBoxesAux

open scoped BigOperators Classical
open Finset ChenCore SieveDirect SwitchBoxes

namespace ChenTwin2h

/-- `N` is divisible by `2 * h` and shares the exact same prime factors as `2 * h`. -/
def SamePrimes2h (N h : ℕ) : Prop :=
  2 * h ∣ N ∧ ∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ 2 * h)

lemma samePrimes2h_mul_two_pow (h k : ℕ) : SamePrimes2h (2 * h * 2 ^ k) h := by
  refine ⟨dvd_mul_right _ _, fun p hp => ?_⟩
  constructor
  · intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact h1
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      subst hp2
      exact dvd_mul_right 2 h
  · intro hd
    exact dvd_mul_of_dvd_left hd _

lemma SamePrimes2h.even {N h : ℕ} (hS : SamePrimes2h N h) : Even N := by
  rcases hS.1 with ⟨m, hm⟩
  exact ⟨h * m, by linarith⟩

lemma SamePrimes2h.coprime_iff {N h m : ℕ} (hS : SamePrimes2h N h) :
    Nat.Coprime N m ↔ Nat.Coprime (2 * h) m := by
  constructor
  · intro hcop
    exact hcop.coprime_dvd_left hS.1
  · intro hcop
    by_contra hnot
    have hg : 1 < Nat.gcd N m := by
      have hne1 : Nat.gcd N m ≠ 1 := hnot
      have hpos : 0 < Nat.gcd N m := by
        by_contra h0
        have h0' : Nat.gcd N m = 0 := by omega
        have hN0 : N = 0 := (Nat.gcd_eq_zero_iff.mp h0').1
        have hm0 : m = 0 := (Nat.gcd_eq_zero_iff.mp h0').2
        rw [hm0, Nat.coprime_zero_right] at hcop
        omega
      omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd N m ≠ 1)
    have hpN : p ∣ N := dvd_trans hpdvd (Nat.gcd_dvd_left N m)
    have hpm : p ∣ m := dvd_trans hpdvd (Nat.gcd_dvd_right N m)
    have hp2h : p ∣ 2 * h := (hS.2 p hp).mp hpN
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp2h hpm)

lemma SamePrimes2h.odd_primeFactors_eq {N h : ℕ} (hN : 1 ≤ N) (hh : 1 ≤ h)
    (hS : SamePrimes2h N h) :
    N.primeFactors.filter (2 < ·) =
      (Finset.Icc 3 (2 * h)).filter (fun r : ℕ => r.Prime ∧ r ∣ h) := by
  ext r
  simp only [mem_filter, Nat.mem_primeFactors, mem_Icc]
  constructor
  · rintro ⟨⟨hrP, hrN, _⟩, hr2⟩
    have hr2h : r ∣ 2 * h := (hS.2 r hrP).mp hrN
    have hrh : r ∣ h := by
      rcases hrP.dvd_mul.mp hr2h with h2 | hh'
      · have := (Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp h2; omega
      · exact hh'
    have hrle : r ≤ 2 * h := (Nat.le_of_dvd (by omega) hrh).trans (by omega)
    exact ⟨⟨by omega, hrle⟩, hrP, hrh⟩
  · rintro ⟨⟨hr3, _⟩, hrP, hrh⟩
    have hr2h : r ∣ 2 * h := dvd_mul_of_dvd_right hrh 2
    have hrN : r ∣ N := (hS.2 r hrP).mpr hr2h
    exact ⟨⟨hrP, hrN, by omega⟩, by omega⟩

noncomputable def twinCandPrimes (N h : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (N - 2 * h - 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N)

noncomputable def twinShiftedCand (N h : ℕ) : Finset ℕ :=
  (twinCandPrimes N h).image (fun p => p + 2 * h)

noncomputable def twinRoughCand (N h : ℕ) : Finset ℕ :=
  (twinShiftedCand N h).filter (fun m => ∀ p ∈ m.primeFactors, (N : ℝ) ^ t0 ≤ (p : ℝ))

noncomputable def twinRoughSqfreeGe3Cand (N h : ℕ) : Finset ℕ :=
  (twinRoughCand N h).filter (fun m => Squarefree m ∧ 3 ≤ m.primeFactors.card)

noncomputable def twinRoughNonSqfreeCand (N h : ℕ) : Finset ℕ :=
  (twinRoughCand N h).filter (fun m => ¬ Squarefree m)

noncomputable def twinGoodCount (N h : ℕ) : ℕ :=
  ((Finset.Icc 2 (N - 2 * h - 1)).filter (fun p : ℕ =>
    p.Prime ∧
      ((p + 2 * h).Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = p + 2 * h))).card

lemma twinShiftedCand_mem_bounds {N h m : ℕ} (hN : 2 * h + 4 ≤ N)
    (hm : m ∈ twinShiftedCand N h) :
    2 ≤ m ∧ m < N := by
  rcases mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases mem_filter.mp hp with ⟨hIcc, _, _⟩
  have hI := mem_Icc.mp hIcc
  omega

lemma twinShiftedCand_coprime_N {N h m : ℕ} (hS : SamePrimes2h N h)
    (hm : m ∈ twinShiftedCand N h) :
    Nat.Coprime m N := by
  rcases mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases mem_filter.mp hp with ⟨_, hpP, hpndvd⟩
  by_contra hnot
  have hpos : 0 < Nat.gcd (p + 2 * h) N :=
    Nat.gcd_pos_of_pos_left N (by have := hpP.pos; omega)
  have hg1 : Nat.gcd (p + 2 * h) N ≠ 1 := hnot
  obtain ⟨r, hrP, hrdvd⟩ := Nat.exists_prime_and_dvd hg1
  have hrN : r ∣ N := dvd_trans hrdvd (Nat.gcd_dvd_right _ _)
  have hr_sum : r ∣ p + 2 * h := dvd_trans hrdvd (Nat.gcd_dvd_left _ _)
  have hr2h : r ∣ 2 * h := (hS.2 r hrP).mp hrN
  have hrp : r ∣ p := (Nat.dvd_add_left hr2h).mp hr_sum
  have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hrP hpP).mp hrp
  subst hr_eq
  exact hpndvd hrN

lemma mem_twinRoughCand_iff_sifted {N h m : ℕ} (hN : 2 * h + 4 ≤ N) (hS : SamePrimes2h N h) :
    m ∈ twinRoughCand N h ↔
      m ∈ twinShiftedCand N h ∧ ∀ p ∈ siftPrimes N 1 ((N : ℝ) ^ t0), ¬ p ∣ m := by
  constructor
  · intro hm
    rcases mem_filter.mp hm with ⟨hmsh, hrough⟩
    have hbd := twinShiftedCand_mem_bounds hN hmsh
    refine ⟨hmsh, fun p hp hpm => ?_⟩
    rcases mem_filter.mp hp with ⟨hpR, hpP, _, _⟩
    have hlt : (p : ℝ) < (N : ℝ) ^ t0 := Nat.lt_ceil.mp (mem_range.mp hpR)
    have hge := hrough p (Nat.mem_primeFactors.mpr ⟨hpP, hpm, by omega⟩)
    linarith
  · rintro ⟨hmsh, hsift⟩
    refine mem_filter.mpr ⟨hmsh, fun p hp => ?_⟩
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hcop : Nat.Coprime m N := twinShiftedCand_coprime_N hS hmsh
    have hpndvdN : ¬ p ∣ N := fun h => hpP.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm h)
    have hp2 : 2 < p := by
      have hge2 := hpP.two_le
      have hne2 : p ≠ 2 := fun h => hpndvdN (h ▸ even_iff_two_dvd.mp hS.even)
      omega
    by_contra hlt
    push Not at hlt
    exact hsift p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hlt), hpP, hp2, by simpa using hpndvdN⟩) hpm

lemma mem_twinRoughCand_t1_iff_sifted {N h m : ℕ} (hN : 2 * h + 4 ≤ N) (hS : SamePrimes2h N h) :
    (m ∈ twinRoughCand N h ∧ ¬ (occVec N m).contains 0) ↔
      m ∈ twinShiftedCand N h ∧ ∀ p ∈ siftPrimes N 1 ((N : ℝ) ^ t1), ¬ p ∣ m := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have ht01 : (N : ℝ) ^ t0 ≤ (N : ℝ) ^ t1 :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by unfold t0 t1; norm_num)
  constructor
  · rintro ⟨hmR, hno0⟩
    rcases mem_filter.mp hmR with ⟨hmsh, hrough⟩
    have hbd := twinShiftedCand_mem_bounds hN hmsh
    refine ⟨hmsh, fun p hp hpm => ?_⟩
    rcases mem_filter.mp hp with ⟨hpR, hpP, _, _⟩
    have hlt : (p : ℝ) < (N : ℝ) ^ t1 := Nat.lt_ceil.mp (mem_range.mp hpR)
    have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP, hpm, by omega⟩
    have hge := hrough p hpmem
    have hbin0 : binOf N p = 0 := by
      unfold binOf
      have h0 : (N : ℝ) ^ cutR 0 ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR 1 := by
        rw [cutR_zero, cutR_one]; exact ⟨hge, hlt⟩
      rw [show List.range 9 = 0 :: List.range' 1 8 by decide]
      simp [h0]
    have hmem_occ : 0 ∈ occVec N m := by
      have hperm : List.Perm (occVec N m) (m.primeFactors.toList.map (binOf N)) :=
        List.mergeSort_perm _ _
      exact hperm.mem_iff.mpr (List.mem_map.mpr ⟨p, mem_toList.mpr hpmem, hbin0⟩)
    exact hno0 (List.elem_eq_true_of_mem hmem_occ)
  · rintro ⟨hmsh, hsift⟩
    have hbd := twinShiftedCand_mem_bounds hN hmsh
    have hge_t1 : ∀ p ∈ m.primeFactors, (N : ℝ) ^ t1 ≤ (p : ℝ) := by
      intro p hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hcop := twinShiftedCand_coprime_N hS hmsh
      have hpndvdN : ¬ p ∣ N := fun h => hpP.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm h)
      have hp2 : 2 < p := by
        have hge2 := hpP.two_le
        have hne2 : p ≠ 2 := fun h => hpndvdN (h ▸ even_iff_two_dvd.mp hS.even)
        omega
      by_contra hlt
      push Not at hlt
      exact hsift p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hlt), hpP, hp2, by simpa using hpndvdN⟩) hpm
    refine ⟨mem_filter.mpr ⟨hmsh, fun p hp => ht01.trans (hge_t1 p hp)⟩, ?_⟩
    intro h0
    have hmem0 : 0 ∈ occVec N m := List.mem_of_elem_eq_true h0
    have hperm : List.Perm (occVec N m) (m.primeFactors.toList.map (binOf N)) :=
      List.mergeSort_perm _ _
    rcases List.mem_map.mp (hperm.mem_iff.mp hmem0) with ⟨p, hp, hbin⟩
    have hpmem : p ∈ m.primeFactors := mem_toList.mp hp
    have hge1 := hge_t1 p hpmem
    have hne0 : binOf N p ≠ 0 := by
      unfold binOf
      rw [show List.range 9 = 0 :: List.range' 1 8 by decide]
      have hnot0 : ¬ ((N : ℝ) ^ cutR 0 ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR 1) := by
        rw [cutR_one]; intro h; linarith
      simp only [List.find?_cons, decide_eq_false hnot0]
      cases hfind : (List.range' 1 8).find? (fun i =>
          decide ((N : ℝ) ^ cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (i + 1))) with
      | none => simp
      | some i =>
        have hi : i ∈ List.range' 1 8 := List.mem_of_find?_eq_some hfind
        simp only [List.mem_range'] at hi
        simp; omega
    exact hne0 hbin

lemma primeFactors_card_le_15_of_bounds {N m : ℕ} (hN : 4 ≤ N) (hm1 : 1 ≤ m) (hmN : m < N)
    (hrough : ∀ p ∈ m.primeFactors, (N : ℝ) ^ t0 ≤ (p : ℝ)) :
    m.primeFactors.card ≤ 15 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hprod_le : ∏ p ∈ m.primeFactors, (p : ℝ) ≤ (m : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  have hpow_le : ((N : ℝ) ^ t0) ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, (p : ℝ) := by
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hNpos.le _) fun p hp => hrough p hp
  have hpow_lt : (N : ℝ) ^ ((m.primeFactors.card : ℝ) * t0) < (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one, mul_comm, Real.rpow_mul hNpos.le, Real.rpow_natCast]
    have hmR : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
    linarith
  have hexp : (m.primeFactors.card : ℝ) * t0 < 1 := by
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le hN1.le hge) hpow_lt
  have hcardR : (m.primeFactors.card : ℝ) < 16 := by unfold t0 at hexp; linarith
  have hcardN : m.primeFactors.card < 16 := by exact_mod_cast hcardR
  omega

private lemma prime_or_semiprime_of_sqfree_card_le_two {m : ℕ} (hm2 : 2 ≤ m)
    (hsq : Squarefree m) (hcard : m.primeFactors.card ≤ 2) :
    m.Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = m := by
  have hm0 : m ≠ 0 := by omega
  have hprod : ∏ q ∈ m.primeFactors, q = m := by
    have hfac := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    calc ∏ q ∈ m.primeFactors, q
        = ∏ q ∈ m.primeFactors, q ^ (m.factorization q) := by
            refine prod_congr rfl fun q hq => ?_
            have hle1 := (Nat.squarefree_iff_factorization_le_one hm0).mp hsq q
            have hge1 : 1 ≤ m.factorization q :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((Nat.support_factorization m).symm ▸ hq))
            rw [le_antisymm hle1 hge1, pow_one]
      _ = m := hfac
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩⟩
  have hcard1 : 1 ≤ m.primeFactors.card := Finset.card_pos.mpr hne
  rcases (show m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 by omega) with h1 | h2
  · rcases Finset.card_eq_one.mp h1 with ⟨p, hset⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hset ▸ mem_singleton_self p)
    rw [hset, prod_singleton] at hprod
    exact Or.inl (hprod ▸ hp)
  · rcases Finset.card_eq_two.mp h2 with ⟨q₁, q₂, hne12, hset⟩
    have hq₁ : q₁.Prime := Nat.prime_of_mem_primeFactors (hset ▸ mem_insert_self q₁ {q₂})
    have hq₂ : q₂.Prime := Nat.prime_of_mem_primeFactors
      (hset ▸ mem_insert_of_mem (mem_singleton_self q₂))
    rw [hset, prod_pair hne12] at hprod
    exact Or.inr ⟨q₁, q₂, hq₁, hq₂, hprod⟩

theorem twin_pointwise_chen_weight_ineq {N h : ℕ} (hN : 2 * h + 4 ≤ N) :
    (∑ m ∈ twinRoughCand N h, weightW (occVec N m))
      - (∑ m ∈ twinRoughSqfreeGe3Cand N h, max (weightW (occVec N m)) 0)
      - 576 * ((twinRoughNonSqfreeCand N h).card : ℝ)
      ≤ 2 * (twinGoodCount N h : ℝ) := by
  let R := twinRoughCand N h
  let S_sq := R.filter Squarefree
  let S_nsq := twinRoughNonSqfreeCand N h
  let S_good := S_sq.filter (fun m => m.primeFactors.card ≤ 2)
  let S_ge3 := twinRoughSqfreeGe3Cand N h
  have hsplit1 : ∑ m ∈ R, weightW (occVec N m) =
      (∑ m ∈ S_sq, weightW (occVec N m)) + ∑ m ∈ S_nsq, weightW (occVec N m) :=
    (Finset.sum_filter_add_sum_filter_not R Squarefree (fun m => weightW (occVec N m))).symm
  have hS_ge3_eq : S_ge3 = S_sq.filter (fun m => ¬ m.primeFactors.card ≤ 2) := by
    ext m
    simp only [S_ge3, twinRoughSqfreeGe3Cand, S_sq, R, mem_filter]
    constructor
    · rintro ⟨hm, hsq, h3⟩; exact ⟨⟨hm, hsq⟩, by omega⟩
    · rintro ⟨⟨hm, hsq⟩, hnot⟩; exact ⟨hm, hsq, by omega⟩
  have hsplit2 : ∑ m ∈ S_sq, weightW (occVec N m) =
      (∑ m ∈ S_good, weightW (occVec N m)) + ∑ m ∈ S_ge3, weightW (occVec N m) := by
    rw [hS_ge3_eq]
    exact (Finset.sum_filter_add_sum_filter_not S_sq (fun m => m.primeFactors.card ≤ 2)
      (fun m => weightW (occVec N m))).symm
  have hge3_le : ∑ m ∈ S_ge3, weightW (occVec N m) ≤
      ∑ m ∈ S_ge3, max (weightW (occVec N m)) 0 :=
    sum_le_sum fun _ _ => le_max_left _ _
  have hnsq_le : ∑ m ∈ S_nsq, weightW (occVec N m) ≤ 576 * (S_nsq.card : ℝ) := by
    calc ∑ m ∈ S_nsq, weightW (occVec N m)
        ≤ ∑ _m ∈ S_nsq, (576 : ℝ) := by
          refine sum_le_sum fun m hm => ?_
          have hmR : m ∈ R := (mem_filter.mp hm).1
          have hmsh := (mem_filter.mp hmR).1
          have hbd := twinShiftedCand_mem_bounds hN hmsh
          have hlen : (occVec N m).length ≤ 15 := by
            rw [occVec_length]
            exact primeFactors_card_le_15_of_bounds (by omega) (by omega) hbd.2 (mem_filter.mp hmR).2
          exact (le_abs_self _).trans (abs_weightW_le_576 hlen)
      _ = 576 * (S_nsq.card : ℝ) := by simp [mul_comm]
  have hgood_sum_le : ∑ m ∈ S_good, weightW (occVec N m) ≤ 2 * (S_good.card : ℝ) := by
    calc ∑ m ∈ S_good, weightW (occVec N m)
        ≤ ∑ _m ∈ S_good, (2 : ℝ) := by
          refine sum_le_sum fun m hm => ?_
          have hcard : m.primeFactors.card ≤ 2 := (mem_filter.mp hm).2
          have hlen : (occVec N m).length ≤ 2 := by rwa [occVec_length]
          exact weightW_le_two_of_le_two_factors hlen
      _ = 2 * (S_good.card : ℝ) := by simp [mul_comm]
  have hcard_le : S_good.card ≤ twinGoodCount N h := by
    unfold twinGoodCount
    refine Finset.card_le_card_of_injOn (fun m => m - 2 * h) ?_ ?_
    · intro m hm
      rcases mem_filter.mp hm with ⟨hm_sq, hcard2⟩
      rcases mem_filter.mp hm_sq with ⟨hmR, hsq⟩
      have hmsh : m ∈ twinShiftedCand N h := (mem_filter.mp hmR).1
      rcases mem_image.mp hmsh with ⟨p, hp, rfl⟩
      rcases mem_filter.mp hp with ⟨hpIcc, hpP, _⟩
      dsimp only
      rw [Nat.add_sub_cancel]
      refine mem_filter.mpr ⟨hpIcc, hpP, ?_⟩
      exact prime_or_semiprime_of_sqfree_card_le_two (by have := hpP.two_le; omega) hsq hcard2
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : 2 * h ≤ m₁ := by
        have hmsh : m₁ ∈ twinShiftedCand N h :=
          (mem_filter.mp (mem_filter.mp (mem_filter.mp hm₁).1).1).1
        rcases mem_image.mp hmsh with ⟨p, _, rfl⟩; omega
      have h2 : 2 * h ≤ m₂ := by
        have hmsh : m₂ ∈ twinShiftedCand N h :=
          (mem_filter.mp (mem_filter.mp (mem_filter.mp hm₂).1).1).1
        rcases mem_image.mp hmsh with ⟨p, _, rfl⟩; omega
      dsimp only at heq
      omega
  have hcard_leR : (S_good.card : ℝ) ≤ (twinGoodCount N h : ℝ) := by exact_mod_cast hcard_le
  linarith

private lemma sum_inv_sq_Icc_le_tw (a b : ℕ) (ha : 2 ≤ a) :
    ∑ r ∈ Icc a b, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  by_cases hab : a ≤ b
  · have hle : ∑ r ∈ Icc a b, (1 : ℝ) / (r : ℝ) ^ 2 ≤
        ∑ r ∈ Icc a b, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := by
      refine sum_le_sum fun r hr => ?_
      have hr2 : 2 ≤ r := le_trans ha (mem_Icc.mp hr).1
      have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
      have h1 : 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / ((r : ℝ) * ((r : ℝ) - 1)) := by
        field_simp [(show (r : ℝ) ≠ 0 by linarith), (show (r : ℝ) - 1 ≠ 0 by linarith)]; ring
      rw [h1]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have htele : ∀ k, a ≤ k →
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

theorem twin_nonSquarefree_rough_small (η : ℝ) (hη : 0 < η) :
    ∃ N₃ : ℕ, 65536 ≤ N₃ ∧ ∀ N h : ℕ,
      N₃ ≤ N → 2 * h + 4 ≤ N →
      576 * ((twinRoughNonSqfreeCand N h).card : ℝ) ≤ η * mainScale N 1 := by
  obtain ⟨Na, hNa4, hNa⟩ := exists_nat_log_pow_le_rpow (c := η / (4608 * 2)) (α := t0)
    (by positivity) (by unfold t0; norm_num) 2
  obtain ⟨Nb, _, hNb⟩ := exists_nat_log_pow_le_rpow (c := η / (4608 * 2)) (α := 1 / 2)
    (by positivity) (by norm_num) 2
  refine ⟨max 65536 (max Na Nb), le_max_left _ _, fun N h hN h2h => ?_⟩
  have hN65 : 65536 ≤ N := (le_max_left _ _).trans hN
  have hNaN : Na ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNbN : Nb ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNt0_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ t0 := by
    have h65R : (2 : ℝ) ^ (16 : ℕ) ≤ (N : ℝ) := by norm_num; exact hN65
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (((16 : ℕ) : ℝ) * t0) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold t0; norm_num)
      _ = ((2 : ℝ) ^ (16 : ℕ)) ^ t0 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (N : ℝ) ^ t0 := Real.rpow_le_rpow (by positivity) h65R (by unfold t0; norm_num)
  set R0 : ℕ := Nat.ceil ((N : ℝ) ^ t0)
  have hR0_ge2 : 2 ≤ R0 := by exact_mod_cast hNt0_ge2.trans (Nat.le_ceil _)
  have hsub : twinRoughNonSqfreeCand N h ⊆
      (Icc R0 (Nat.sqrt N)).biUnion (fun r => (range (N + 1)).filter (fun m => r ^ 2 ∣ m)) := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hmR, hnsq⟩
    rcases mem_filter.mp hmR with ⟨hmsh, hrough⟩
    have hbd := twinShiftedCand_mem_bounds h2h hmsh
    have hex : ∃ r : ℕ, r.Prime ∧ r * r ∣ m := by
      by_contra h0; push Not at h0
      exact hnsq (Nat.squarefree_iff_prime_squarefree.mpr fun r hr => h0 r hr)
    rcases hex with ⟨r, hrP, hrr⟩
    have hrm : r ∣ m := dvd_trans (dvd_mul_left r r) hrr
    have hr_pf : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hrm, by omega⟩
    exact mem_biUnion.mpr ⟨r,
      mem_Icc.mpr ⟨Nat.ceil_le.mpr (hrough r hr_pf),
        Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega) hrr).trans hbd.2.le)⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa [sq] using hrr⟩⟩
  have hcard_nat : (twinRoughNonSqfreeCand N h).card ≤ ∑ r ∈ Icc R0 (Nat.sqrt N), (N / r ^ 2 + 1) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun r hr => ?_))
    have hsq_le := ExceptionalModuli.square_hits_le N 1 0 r (Nat.coprime_one_left r)
    simp only [one_mul, Nat.ModEq, Nat.mod_one, true_and] at hsq_le
    exact hsq_le
  have hcard_R : ((twinRoughNonSqfreeCand N h).card : ℝ) ≤
      2 * ((N : ℝ) / (N : ℝ) ^ t0 + Real.sqrt (N : ℝ)) := by
    have h1 : ((twinRoughNonSqfreeCand N h).card : ℝ) ≤
        ∑ r ∈ Icc R0 (Nat.sqrt N), ((N : ℝ) / (r : ℝ) ^ 2 + 1) := by
      have hcast : ((twinRoughNonSqfreeCand N h).card : ℝ) ≤
          ∑ r ∈ Icc R0 (Nat.sqrt N), (((N / r ^ 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_nat
      refine hcast.trans (sum_le_sum fun r _ => ?_)
      have hd : ((N / r ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((r ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at hd; linarith
    rw [sum_add_distrib] at h1
    have hsum1 : ∑ r ∈ Icc R0 (Nat.sqrt N), (N : ℝ) / (r : ℝ) ^ 2 ≤ 2 * ((N : ℝ) / (N : ℝ) ^ t0) := by
      have hfac : ∑ r ∈ Icc R0 (Nat.sqrt N), (N : ℝ) / (r : ℝ) ^ 2 =
          (N : ℝ) * ∑ r ∈ Icc R0 (Nat.sqrt N), (1 : ℝ) / (r : ℝ) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      have hinv : 1 / ((R0 : ℝ) - 1) ≤ 2 / (N : ℝ) ^ t0 := by
        have : (N : ℝ) ^ t0 ≤ (R0 : ℝ) := Nat.le_ceil _
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      rw [hfac]
      calc (N : ℝ) * ∑ r ∈ Icc R0 (Nat.sqrt N), (1 : ℝ) / (r : ℝ) ^ 2
          ≤ (N : ℝ) * (1 / ((R0 : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_tw R0 (Nat.sqrt N) hR0_ge2) hNpos.le
        _ ≤ (N : ℝ) * (2 / (N : ℝ) ^ t0) := mul_le_mul_of_nonneg_left hinv hNpos.le
        _ = 2 * ((N : ℝ) / (N : ℝ) ^ t0) := by ring
    have hsum2 : ∑ _r ∈ Icc R0 (Nat.sqrt N), (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      have hle : (Icc R0 (Nat.sqrt N)).card ≤ Nat.sqrt N := by rw [Nat.card_Icc]; omega
      exact (by exact_mod_cast hle : ((Icc R0 (Nat.sqrt N)).card : ℝ) ≤ (Nat.sqrt N : ℝ)).trans
        (Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N))
    linarith [Real.sqrt_nonneg (N : ℝ)]
  have hpart1 : 576 * 2 * ((N : ℝ) / (N : ℝ) ^ t0) ≤ (η / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hmul : 2304 * 2 * (Real.log (N : ℝ)) ^ 2 ≤ (η / 2) * (N : ℝ) ^ t0 := by
      have := mul_le_mul_of_nonneg_left (hNa N hNaN) (by norm_num : (0 : ℝ) ≤ 2304 * 2)
      linarith [show (2304 * 2 : ℝ) * (η / (4608 * 2) * (N : ℝ) ^ t0) = (η / 2) * (N : ℝ) ^ t0 by ring]
    rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos _) (sq_pos_of_pos hlog)]
    have hnn : 0 ≤ η * (N : ℝ) ^ t0 := by positivity
    nlinarith [hNpos]
  have hpart2 : 576 * 2 * Real.sqrt (N : ℝ) ≤ (η / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hmul : 2304 * 2 * (Real.log (N : ℝ)) ^ 2 ≤ (η / 2) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left (hNb N hNbN) (by norm_num : (0 : ℝ) ≤ 2304 * 2)
      linarith [show (2304 * 2 : ℝ) * (η / (4608 * 2) * (N : ℝ) ^ (1 / 2 : ℝ)) =
        (η / 2) * (N : ℝ) ^ (1 / 2 : ℝ) by ring]
    rw [le_div_iff₀ (sq_pos_of_pos hlog), Real.sqrt_eq_rpow]
    have hnn : 0 ≤ η * (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
    calc 576 * 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2
        = (N : ℝ) ^ (1 / 2 : ℝ) * (576 * 2 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * ((η / 4) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (η / 4) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = (η / 4) * (N : ℝ) := by
          rw [← Real.rpow_add hNpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hms := mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
  simp only [Nat.cast_one, one_mul] at hms
  have htot : 576 * ((twinRoughNonSqfreeCand N h).card : ℝ) ≤
      η * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    have hring : η * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        (η / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 + (η / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    linarith
  exact htot.trans (mul_le_mul_of_nonneg_left hms hη.le)

end ChenTwin2h
