import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.MertensTwoVar
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.LinearSieveInduction.MertensCond
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore

/-!
# Chen Sieve Mertens Condition, Euler Product Asymptotics, and Prime Box Integrals

Track 2A main module for `ChenProgressionsNThirtieth`. Re-exports `MertensCore`
(`mertens_reciprocal_sum`, `mertens_third_asymptotic`) and proves:
3. `chen_allLevelsMertensCond`: `AllLevelsMertensCond` for `ChenCore.chenG` on large sifting primes.
4. `chen_eulerProd_asymp`: uniform asymptotic for `eulerProd chenG (siftPrimes N d z)`.
5. `prime_reciprocal_box_integral`, `prime_reciprocal_box_integral_weighted`, and
   `prime_directIterSum_tendsto`: unweighted and continuous-kernel prime box reciprocal integrals.
-/

namespace ChenMertens

open Filter MeasureTheory Topology
open scoped BigOperators

/-! ### 3. All-Levels Two-Variable Mertens Condition for Chen Sieve -/

/-- Required Theorem 3: `AllLevelsMertensCond` for `ChenCore.chenG` on sifting primes `≥ u₀`. -/
theorem chen_allLevelsMertensCond {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℝ, Real.exp 10.1 ≤ u₀ ∧
      ∀ (N d : ℕ) (z : ℝ),
        BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG
          ((ChenCore.siftPrimes N d z).filter (fun p => u₀ ≤ (p : ℝ))) (1 + ε) := by
  set δ : ℝ := Real.log (1 + ε)
  have hδ : 0 < δ := Real.log_pos (by linarith)
  set C' : ℝ := mertensC + 1
  have hC' : 0 < C' := by linarith [mertensC_pos]
  set u₀ : ℝ := max (Real.exp 10.1) (max (4.0004 / δ) (Real.exp (4 * C' / δ)))
  have hu_exp : Real.exp 10.1 ≤ u₀ := le_max_left _ _
  have hu_div : 4.0004 / δ ≤ u₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hu_log_exp : Real.exp (4 * C' / δ) ≤ u₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hu_pos : 0 < u₀ := lt_of_lt_of_le (Real.exp_pos 10.1) hu_exp
  have hu_gt2 : 2 < u₀ := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 1 ≤ Real.exp 10.1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hlog_u₀_ge : 4 * C' / δ ≤ Real.log u₀ := by
    calc 4 * C' / δ = Real.log (Real.exp (4 * C' / δ)) := (Real.log_exp _).symm
      _ ≤ Real.log u₀ := Real.log_le_log (Real.exp_pos _) hu_log_exp
  have hlog_u₀_pos : 0 < Real.log u₀ := Real.log_pos (by linarith)
  set E_bd : ℝ := C' / Real.log u₀
  have hE_bd_nn : 0 ≤ E_bd := div_nonneg hC'.le hlog_u₀_pos.le
  have h2u_le : 2.0002 / u₀ ≤ δ / 2 := by
    rw [div_le_iff₀ hu_pos]
    have h1 : (4.0004 / δ) * (δ / 2) = 2.0002 := by field_simp [hδ.ne']; ring
    nlinarith
  have hE_le : E_bd ≤ δ / 4 := by
    dsimp only [E_bd]
    rw [div_le_iff₀ hlog_u₀_pos]
    have h1 : (4 * C' / δ) * (δ / 4) = C' := by field_simp [hδ.ne']
    nlinarith
  have hK_le : Real.exp (2.0002 / u₀ + E_bd + E_bd) ≤ 1 + ε := by
    calc Real.exp (2.0002 / u₀ + E_bd + E_bd)
        ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      _ = 1 + ε := Real.exp_log (by linarith)
  have hK_ge1 : 1 ≤ Real.exp (2.0002 / u₀ + E_bd + E_bd) :=
    Real.one_le_exp (by positivity)
  refine ⟨u₀, hu_exp, fun N d z => ?_⟩
  set P' : Finset ℕ := (ChenCore.siftPrimes N d z).filter (fun p => u₀ ≤ (p : ℝ))
  have hP'_prop : ∀ p ∈ P', p.Prime ∧ u₀ ≤ (p : ℝ) ∧ ¬ p ∣ N * d := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hsift, hpu⟩
    rcases Finset.mem_filter.mp hsift with ⟨_, hpp, _, hndvd⟩
    exact ⟨hpp, hpu, hndvd⟩
  have hE_mono : ∀ x : ℝ, u₀ ≤ x → C' / Real.log x ≤ E_bd := fun x hx =>
    div_le_div_of_nonneg_left hC'.le hlog_u₀_pos (Real.log_le_log hu_pos hx)
  have hfrom_raw := BuchstabSwitching.allLevelsMertensCondFrom_of_large_u
    chen_mertensSumBounds hu_exp hE_mono hE_mono hK_ge1 (N := N * d) P' hP'_prop
  have hg_raw_le : ∀ p ∈ P', (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
    intro p hp
    have hp3 : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt2 (hP'_prop p hp).2.1
    rw [div_le_one (by linarith)]
    linarith
  have hfrom_eps := hfrom_raw.mono_K hg_raw_le hK_le
  have hfrom_chenG : BuchstabSwitching.AllLevelsMertensCondFrom ChenCore.chenG P' u₀ (1 + ε) := by
    intro w z₁ hw huw hwz
    have hVeq : ∀ x : ℝ,
        BuchstabSwitching.sieveV ChenCore.chenG (P'.filter (fun p : ℕ => (p : ℝ) < x)) =
        BuchstabSwitching.sieveV (fun p : ℕ => 1 / ((p : ℝ) - 1))
          (P'.filter (fun p : ℕ => (p : ℝ) < x)) := by
      intro x
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpP' : p ∈ P' := Finset.filter_subset _ P' hp
      have hp2 : 2 < p := by
        have : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt2 (hP'_prop p hpP').2.1
        exact_mod_cast this
      simp [ChenCore.chenG, hp2]
    rw [hVeq w, hVeq z₁]
    exact hfrom_eps hw huw hwz
  refine BjsBridge.allLevelsMertensCond_of_from_and_ge ?_ (fun p hp => (hP'_prop p hp).2.1)
    (by linarith) hfrom_chenG
  intro p hp
  have hp2 : 2 < p := by
    have : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt2 (hP'_prop p hp).2.1
    exact_mod_cast this
  have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  simp only [ChenCore.chenG, hp2, ↓reduceIte]
  rw [div_le_one (by linarith)]
  linarith

/-! ### 4. Uniform Asymptotic for `eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z)` -/

private lemma card_primeFactors_ge_rpow_le {N d : ℕ} {α : ℝ} {z : ℝ}
    (hN : 2 ≤ N) (hd1 : 1 ≤ d) (hd30 : d ^ 30 ≤ N) (hα : 0 < α) (hz : (N : ℝ) ^ α ≤ z) :
    (((N * d).primeFactors).filter (fun p : ℕ => z ≤ (p : ℝ))).card ≤ Nat.floor (2 / α) := by
  set S : Finset ℕ := ((N * d).primeFactors).filter (fun p : ℕ => z ≤ (p : ℝ))
  have hNd_pos : 0 < N * d := Nat.mul_pos (by omega) (by omega)
  have hNd_le : (N * d : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
    have hdN : d ≤ N := by
      have h1 : d ≤ d ^ 30 := Nat.le_self_pow (by decide : 30 ≠ 0) d
      exact h1.trans hd30
    have hnat : N * d ≤ N * N := Nat.mul_le_mul_left N hdN
    have hR : ((N * d : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    rw [show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) * (N : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
    exact hR
  have hdvd : (∏ p ∈ S, p) ∣ N * d := by
    have hsub : S ⊆ (N * d).primeFactors := Finset.filter_subset _ _
    have hprod_dvd : (∏ p ∈ S, p) ∣ ∏ p ∈ (N * d).primeFactors, p :=
      Finset.prod_dvd_prod_of_subset S (N * d).primeFactors id hsub
    exact hprod_dvd.trans (Nat.prod_primeFactors_dvd (N * d))
  have hprod_le : (∏ p ∈ S, (p : ℝ)) ≤ (N * d : ℝ) := by
    have hnat : (∏ p ∈ S, p) ≤ N * d := Nat.le_of_dvd hNd_pos hdvd
    rw [← Nat.cast_prod]
    exact_mod_cast hnat
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hz
  have hpow_le : z ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    calc z ^ S.card = ∏ _p ∈ S, z := (Finset.prod_const z).symm
      _ ≤ ∏ p ∈ S, (p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => hz_pos.le) (fun p hp => (Finset.mem_filter.mp hp).2)
  have hNpow : (N : ℝ) ^ (α * (S.card : ℝ)) ≤ (N : ℝ) ^ (2 : ℝ) := by
    calc (N : ℝ) ^ (α * (S.card : ℝ))
        = ((N : ℝ) ^ α) ^ (S.card : ℕ) := by
          rw [Real.rpow_mul hN_pos.le, Real.rpow_natCast]
      _ ≤ z ^ S.card := pow_le_pow_left₀ (Real.rpow_pos_of_pos hN_pos _).le hz S.card
      _ ≤ (N : ℝ) ^ (2 : ℝ) := hpow_le.trans (hprod_le.trans hNd_le)
  have hexp_le : α * (S.card : ℝ) ≤ 2 := (Real.rpow_le_rpow_left_iff hN_gt1).mp hNpow
  have hcard_le : (S.card : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hα]; linarith
  exact Nat.le_floor hcard_le

private lemma card_large_primeFactors_le {N d : ℕ} {z : ℝ}
    (hN : 2 ≤ N) (hd1 : 1 ≤ d) (hd30 : d ^ 30 ≤ N) (hz : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ z) :
    (((N * d).primeFactors).filter (fun p : ℕ => z ≤ (p : ℝ))).card ≤ 64 := by
  have hα : 0 < ChenCore.t0 / 2 := by unfold ChenCore.t0; norm_num
  have h1 := card_primeFactors_ge_rpow_le hN hd1 hd30 hα hz
  have h2 : Nat.floor (2 / (ChenCore.t0 / 2)) ≤ 64 := by
    have hlt : Nat.floor (2 / (ChenCore.t0 / 2)) < 65 :=
      (Nat.floor_lt (by unfold ChenCore.t0; norm_num)).mpr (by unfold ChenCore.t0; norm_num)
    omega
  exact h1.trans h2

private lemma tendsto_twinConst_partial :
    Tendsto
      (fun z : ℝ => ∏ p ∈ (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2))
      atTop (𝓝 ChenCore.twinConst) := by
  let g : ℕ → ℝ := fun p => if 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hhp_p : HasProd (fun p : Nat.Primes => g (p : ℕ)) ChenCore.twinConst :=
    ChenCore.multipliable_twinConst.hasProd
  have hhp_n : HasProd (fun n : ℕ => if n.Prime then g n else 1) ChenCore.twinConst :=
    (Nat.Primes.hasProd_iff_hasProd_ite g).mp hhp_p
  have hnat : Tendsto (fun n : ℕ => ∏ p ∈ Finset.range n, if p.Prime then g p else 1)
      atTop (𝓝 ChenCore.twinConst) :=
    hhp_n.tendsto_prod_nat
  have hceil_atTop : Tendsto (fun z : ℝ => Nat.ceil z) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨(N : ℝ), fun z hz => by
      have h1 : (N : ℝ) ≤ (Nat.ceil z : ℝ) := hz.trans (Nat.le_ceil z)
      exact_mod_cast h1⟩
  refine (hnat.comp hceil_atTop).congr fun z => ?_
  dsimp only [Function.comp_apply, g]
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases h1 : p.Prime <;> by_cases h2 : 2 < p <;> simp [h1, h2]

private lemma eulerProd_chenG_ratio_eq {N d : ℕ} {z : ℝ} (hNd : N * d ≠ 0) (hz : 2 < z) :
    BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) /
      (2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) =
    ((∏ p ∈ (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2)) / ChenCore.twinConst) *
    ((Real.log z * ∏ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
        Real.exp (-Real.eulerMascheroniConstant)) *
    (∏ p ∈ ((N * d).primeFactors.filter (2 < ·)).filter (fun p : ℕ => z ≤ (p : ℝ)),
        ((p : ℝ) - 2) / ((p : ℝ) - 1)) := by
  set Pgt2 : Finset ℕ := (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p)
  set Pall : Finset ℕ := (Finset.range (Nat.ceil z)).filter Nat.Prime
  set Dgt2 : Finset ℕ := (N * d).primeFactors.filter (2 < ·)
  set Dlt : Finset ℕ := Dgt2.filter (fun p => (p : ℝ) < z)
  set Dge : Finset ℕ := Dgt2.filter (fun p => z ≤ (p : ℝ))
  have hPall_eq : Pall = insert 2 Pgt2 := by
    ext p
    simp only [Pall, Pgt2, Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
    constructor
    · rintro ⟨hpz, hpp⟩
      rcases eq_or_lt_of_le hpp.two_le with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨hpz, hpp, hgt⟩
    · rintro (rfl | ⟨hpz, hpp, _⟩)
      · exact ⟨Nat.lt_ceil.mpr (by exact_mod_cast hz), Nat.prime_two⟩
      · exact ⟨hpz, hpp⟩
  have h2not : 2 ∉ Pgt2 := by simp [Pgt2]
  have hPall_prod : ∏ p ∈ Pall, (1 - 1 / (p : ℝ)) =
      (1 / 2 : ℝ) * ∏ p ∈ Pgt2, (1 - 1 / (p : ℝ)) := by
    rw [hPall_eq, Finset.prod_insert h2not]
    norm_num
  have hPgt2_split : Pgt2 = ChenCore.siftPrimes N d z ∪ Dlt := by
    ext p
    simp only [Pgt2, ChenCore.siftPrimes, Dlt, Dgt2, Finset.mem_union, Finset.mem_filter,
      Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpz, hpp, hp2⟩
      by_cases hdvd : p ∣ N * d
      · exact Or.inr ⟨⟨⟨hpp, hdvd, hNd⟩, hp2⟩, Nat.lt_ceil.mp hpz⟩
      · exact Or.inl ⟨hpz, hpp, hp2, hdvd⟩
    · rintro (⟨hpz, hpp, hp2, _⟩ | ⟨⟨⟨hpp, _, _⟩, hp2⟩, hpz⟩)
      · exact ⟨hpz, hpp, hp2⟩
      · exact ⟨Nat.lt_ceil.mpr hpz, hpp, hp2⟩
  have hPgt2_disj : Disjoint (ChenCore.siftPrimes N d z) Dlt := by
    rw [Finset.disjoint_left]
    intro p hs hd
    have hndvd := (Finset.mem_filter.mp hs).2.2.2
    have hdvd := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).2.1
    exact hndvd hdvd
  have hDgt2_split : Dgt2 = Dlt ∪ Dge := by
    ext p
    simp only [Dlt, Dge, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_or_ge (p : ℝ) z with hlt | hge
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hge⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hDgt2_disj : Disjoint Dlt Dge := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hfactor : ∀ p ∈ Pgt2,
      (1 - ChenCore.chenG p) = (1 - 1 / ((p : ℝ) - 1) ^ 2) * (1 - 1 / (p : ℝ)) := by
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hPgt2_prod : (∏ p ∈ ChenCore.siftPrimes N d z, (1 - ChenCore.chenG p)) *
      (∏ p ∈ Dlt, (((p : ℝ) - 2) / ((p : ℝ) - 1))) =
      (∏ p ∈ Pgt2, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (∏ p ∈ Pgt2, (1 - 1 / (p : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    have h1 : ∏ p ∈ Pgt2, (1 - ChenCore.chenG p) =
        ∏ p ∈ Pgt2, ((1 - 1 / ((p : ℝ) - 1) ^ 2) * (1 - 1 / (p : ℝ))) :=
      Finset.prod_congr rfl hfactor
    rw [← h1, hPgt2_split, Finset.prod_union hPgt2_disj]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  have hDlt_cancel : (∏ p ∈ Dlt, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
      (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp2 : (2 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  have hDge_cancel : (∏ p ∈ Dge, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
      (∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp2 : (2 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  have hDge_ne : (∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hDge_cancel; norm_num at hDge_cancel
  have hsf_eq : ChenCore.singularFactor N d =
      ChenCore.twinConst * (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    unfold ChenCore.singularFactor
    change ChenCore.twinConst * ∏ p ∈ Dgt2, (((p : ℝ) - 1) / ((p : ℝ) - 2)) = _
    rw [hDgt2_split, Finset.prod_union hDgt2_disj, mul_assoc]
  have htc_ne : ChenCore.twinConst ≠ 0 := ChenCore.twinConst_pos.ne'
  have hexp_ne : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := (Real.exp_pos _).ne'
  have hlogz_ne : Real.log z ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hDlt_inv : (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hDlt_cancel; norm_num at hDlt_cancel
  have hE_eq : BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) =
      (∏ p ∈ Pgt2, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (2 * ∏ p ∈ Pall, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    unfold BuchstabSwitching.eulerProd
    have hmul : (∏ p ∈ ChenCore.siftPrimes N d z, (1 - ChenCore.chenG p)) =
        ((∏ p ∈ Pgt2, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (∏ p ∈ Pgt2, (1 - 1 / (p : ℝ)))) *
          (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      calc ∏ p ∈ ChenCore.siftPrimes N d z, (1 - ChenCore.chenG p)
          = (∏ p ∈ ChenCore.siftPrimes N d z, (1 - ChenCore.chenG p)) *
              ((∏ p ∈ Dlt, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
               (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2)))) := by rw [hDlt_cancel, mul_one]
        _ = ((∏ p ∈ ChenCore.siftPrimes N d z, (1 - ChenCore.chenG p)) *
              (∏ p ∈ Dlt, (((p : ℝ) - 2) / ((p : ℝ) - 1)))) *
              (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by ring
        _ = _ := by rw [hPgt2_prod]
    rw [hmul, hPall_prod]
    ring
  rw [hE_eq, hsf_eq]
  have hge_inv : (∏ p ∈ Dge, (((p : ℝ) - 2) / ((p : ℝ) - 1))) =
      (∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hDge_cancel
  rw [hge_inv]
  field_simp [htc_ne, hexp_ne, hlogz_ne, hDlt_inv, hDge_ne]

/-- Required Theorem 4: Uniform relative asymptotic for `eulerProd chenG (siftPrimes N d z)`. -/
theorem chen_eulerProd_asymp :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N d : ℕ, ∀ z : ℝ,
      N₀ ≤ N → Even N → 1 ≤ d → d ^ 30 ≤ N →
      (N : ℝ) ^ (ChenCore.t0 / 2) ≤ z → z ≤ (N : ℝ) →
      |BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) /
          (2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) - 1| ≤ ε := by
  intro ε hε
  set δ : ℝ := min (1 / 4) (ε / 10)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hF1_lim : Tendsto
      (fun z : ℝ => (∏ p ∈ (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2)) / ChenCore.twinConst) atTop (𝓝 1) := by
    have h := tendsto_twinConst_partial.div_const ChenCore.twinConst
    rwa [div_self ChenCore.twinConst_pos.ne'] at h
  have hF2_lim : Tendsto
      (fun z : ℝ => (Real.log z * ∏ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime,
        (1 - 1 / (p : ℝ))) / Real.exp (-Real.eulerMascheroniConstant)) atTop (𝓝 1) := by
    have h := mertens_third_asymptotic.div_const (Real.exp (-Real.eulerMascheroniConstant))
    rwa [div_self (Real.exp_pos _).ne'] at h
  rw [Metric.tendsto_atTop] at hF1_lim hF2_lim
  obtain ⟨Z₁, hZ₁⟩ := hF1_lim δ hδ
  obtain ⟨Z₂, hZ₂⟩ := hF2_lim δ hδ
  set Z₃ : ℝ := 64 / δ + 2
  set Z : ℝ := max 4 (max Z₁ (max Z₂ Z₃))
  have hZ4 : 4 ≤ Z := le_max_left _ _
  have hZpos : 0 < Z := by linarith
  have ht0_pos : 0 < ChenCore.t0 / 2 := by unfold ChenCore.t0; norm_num
  set N₀ : ℕ := max 2 (Nat.ceil (Z ^ ((ChenCore.t0 / 2)⁻¹)))
  refine ⟨N₀, fun N d z hN _hEven hd1 hd30 hz_lo _hz_hi => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hZ_le_z : Z ≤ z := by
    have hNge : Z ^ ((ChenCore.t0 / 2)⁻¹) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (Z ^ ((ChenCore.t0 / 2)⁻¹)) ≤ N := (le_max_right _ _).trans hN
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    calc Z = (Z ^ ((ChenCore.t0 / 2)⁻¹)) ^ (ChenCore.t0 / 2) := by
          rw [← Real.rpow_mul hZpos.le, inv_mul_cancel₀ ht0_pos.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ (ChenCore.t0 / 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hZpos.le _) hNge ht0_pos.le
      _ ≤ z := hz_lo
  have hz4 : 4 ≤ z := hZ4.trans hZ_le_z
  have hNd_ne : N * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  rw [eulerProd_chenG_ratio_eq hNd_ne (by linarith)]
  set F1 := (∏ p ∈ (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p),
      (1 - 1 / ((p : ℝ) - 1) ^ 2)) / ChenCore.twinConst
  set F2 := (Real.log z * ∏ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime,
      (1 - 1 / (p : ℝ))) / Real.exp (-Real.eulerMascheroniConstant)
  set Dge := ((N * d).primeFactors.filter (2 < ·)).filter (fun p : ℕ => z ≤ (p : ℝ))
  set F3 := ∏ p ∈ Dge, ((p : ℝ) - 2) / ((p : ℝ) - 1)
  have hF1 : |F1 - 1| ≤ δ := by
    have := hZ₁ z (((le_max_left _ _).trans (le_max_right _ _)).trans hZ_le_z)
    rw [Real.dist_eq] at this; exact this.le
  have hF2 : |F2 - 1| ≤ δ := by
    have := hZ₂ z ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hZ_le_z)
    rw [Real.dist_eq] at this; exact this.le
  have hF3_le1 : F3 ≤ 1 := by
    calc F3 ≤ ∏ _p ∈ Dge, (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
          · have hp2 : (2 : ℝ) < (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            exact div_nonneg (by linarith) (by linarith)
          · have hp2 : (2 : ℝ) < (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            rw [div_le_one (by linarith)]; linarith
      _ = 1 := Finset.prod_const_one
  have hcard64 : Dge.card ≤ 64 := by
    have hsub : Dge ⊆ ((N * d).primeFactors).filter (fun p : ℕ => z ≤ (p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
    exact (Finset.card_le_card hsub).trans (card_large_primeFactors_le hN2 hd1 hd30 hz_lo)
  have hbase_nn : 0 ≤ 1 - 1 / (z - 1) := by
    have : 1 / (z - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hbase_le1 : 1 - 1 / (z - 1) ≤ 1 := by
    have : 0 ≤ 1 / (z - 1) := one_div_nonneg.mpr (by linarith)
    linarith
  have hF3_ge : (1 - 1 / (z - 1)) ^ 64 ≤ F3 := by
    calc (1 - 1 / (z - 1)) ^ 64
        ≤ (1 - 1 / (z - 1)) ^ Dge.card := pow_le_pow_of_le_one hbase_nn hbase_le1 hcard64
      _ = ∏ _p ∈ Dge, (1 - 1 / (z - 1)) := (Finset.prod_const _).symm
      _ ≤ F3 := by
          refine Finset.prod_le_prod₀ (fun _ _ => hbase_nn) fun p hp => ?_
          have hpz : z ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2
          have hp1 : 0 < (p : ℝ) - 1 := by linarith
          have heq : ((p : ℝ) - 2) / ((p : ℝ) - 1) = 1 - 1 / ((p : ℝ) - 1) := by
            field_simp [hp1.ne']; ring
          rw [heq]
          have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / (z - 1) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
  have hF3 : |F3 - 1| ≤ δ := by
    have hZ3_le : Z₃ ≤ z :=
      (le_max_right Z₂ Z₃).trans
        ((le_max_right Z₁ (max Z₂ Z₃)).trans ((le_max_right 4 (max Z₁ (max Z₂ Z₃))).trans hZ_le_z))
    have hbern := one_add_mul_le_pow (a := -(1 / (z - 1))) (by
      have : 1 / (z - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith) 64
    have hbern' : 1 - 64 / (z - 1) ≤ (1 - 1 / (z - 1)) ^ 64 := by
      have hl : 1 + ((64 : ℕ) : ℝ) * (-(1 / (z - 1))) = 1 - 64 / (z - 1) := by push_cast; ring
      have hr : 1 + -(1 / (z - 1)) = 1 - 1 / (z - 1) := by ring
      rwa [hl, hr] at hbern
    have h64_le : 64 / (z - 1) ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : 64 / δ ≤ z - 1 := by dsimp only [Z₃] at hZ3_le; linarith
      calc (64 : ℝ) = δ * (64 / δ) := by field_simp [hδ.ne']
        _ ≤ δ * (z - 1) := mul_le_mul_of_nonneg_left h1 hδ.le
    rw [abs_le]
    constructor <;> linarith
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : δ ≤ ε / 10 := min_le_right _ _
  have hF1b := abs_le.mp hF1
  have hF2b := abs_le.mp hF2
  have hF3b := abs_le.mp hF3
  have hprod_id : F1 * F2 * F3 - 1 =
      (F1 - 1) * F2 * F3 + (F2 - 1) * F3 + (F3 - 1) := by ring
  rw [hprod_id]
  have hF2_abs : |F2| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
  have hF3_abs : |F3| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have ht1 : |(F1 - 1) * F2 * F3| ≤ (5 / 4) * δ := by
    rw [abs_mul, abs_mul]
    calc |F1 - 1| * |F2| * |F3| ≤ δ * (5 / 4) * 1 := by gcongr
      _ = (5 / 4) * δ := by ring
  have ht2 : |(F2 - 1) * F3| ≤ δ := by
    rw [abs_mul]
    calc |F2 - 1| * |F3| ≤ δ * 1 := by gcongr
      _ = δ := mul_one _
  have htri1 := abs_add_le ((F1 - 1) * F2 * F3 + (F2 - 1) * F3) (F3 - 1)
  have htri2 := abs_add_le ((F1 - 1) * F2 * F3) ((F2 - 1) * F3)
  linarith

/-- Multiplicative form of `chen_eulerProd_asymp` for direct use in sieve evaluation. -/
theorem chen_eulerProd_asymp_mul :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N d : ℕ, ∀ z : ℝ,
      N₀ ≤ N → Even N → 1 ≤ d → d ^ 30 ≤ N →
      (N : ℝ) ^ (ChenCore.t0 / 2) ≤ z → z ≤ (N : ℝ) →
      |BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) -
          2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) / Real.log z| ≤
        ε * (2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := chen_eulerProd_asymp ε hε
  refine ⟨max N₀ 2, fun N d z hN hEven hd1 hd30 hz_lo hz_hi => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have ht0_pos : 0 < ChenCore.t0 / 2 := by unfold ChenCore.t0; norm_num
  have hz1 : 1 < z := lt_of_lt_of_le (Real.one_lt_rpow hN_gt1 ht0_pos) hz_lo
  set M := 2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  have hM_pos : 0 < M := by
    dsimp only [M]
    exact div_pos (mul_pos (mul_pos (by norm_num) (ChenCore.singularFactor_pos N d))
      (Real.exp_pos _)) (Real.log_pos hz1)
  have h := hN₀ N d z ((le_max_left _ _).trans hN) hEven hd1 hd30 hz_lo hz_hi
  have heq : BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) - M =
      (BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) / M - 1) * M := by
    field_simp [hM_pos.ne']
  rw [heq, abs_mul, abs_of_pos hM_pos]
  exact mul_le_mul_of_nonneg_right h hM_pos.le

/-! ### 5. Weighted and Unweighted Prime Reciprocal Box Integrals -/

/-- Primes `p` in the exponential bin `[N^a, N^b)`. -/
noncomputable def primeBin (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (Finset.Ico (Nat.ceil ((N : ℝ) ^ a)) (Nat.ceil ((N : ℝ) ^ b))).filter Nat.Prime

/-- Primes `p` in `[N^a, N^b)` coprime to `N * d`. -/
noncomputable def primeBinCoprime (N d : ℕ) (a b : ℝ) : Finset ℕ :=
  (primeBin N a b).filter (fun p => ¬ p ∣ N * d)

/-- Iterated reciprocal prime sum with coprimality (`¬ p ∣ N * d`) and distinctness (`p ∉ used`). -/
noncomputable def primeIterSum (N d : ℕ) (Φ : ℝ → ℝ) : List (ℝ × ℝ) → Finset ℕ → ℝ → ℝ
  | [], _, rem => Φ rem
  | (a, b) :: rest, used, rem =>
      ∑ p ∈ (primeBinCoprime N d a b).filter (fun p => p ∉ used),
        (1 / ((p : ℝ) - 1)) *
          primeIterSum N d Φ rest (insert p used) (rem - Real.log (p : ℝ) / Real.log (N : ℝ))

/-- Unrestricted iterated reciprocal prime sum over `primeBin N a b`. -/
noncomputable def primeIterSumFull (N : ℕ) (Φ : ℝ → ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], rem => Φ rem
  | (a, b) :: rest, rem =>
      ∑ p ∈ primeBin N a b,
        (1 / ((p : ℝ) - 1)) *
          primeIterSumFull N Φ rest (rem - Real.log (p : ℝ) / Real.log (N : ℝ))

/-- Exact iterated logarithmic integral over a list of boxes `[(a_i, b_i)]`. -/
noncomputable def iterLogIntegral (Φ : ℝ → ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], rem => Φ rem
  | (a, b) :: rest, rem =>
      ∫ x in a..b, (1 / x) * iterLogIntegral Φ rest (rem - x)

theorem mem_primeBin_iff {N p : ℕ} {a b : ℝ} :
    p ∈ primeBin N a b ↔ p.Prime ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b := by
  unfold primeBin
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
  tauto

lemma log_div_log_mem_Ico_of_mem_primeBin {N p : ℕ} {a b : ℝ} (hN : 2 ≤ N)
    (hp : p ∈ primeBin N a b) :
    a ≤ Real.log (p : ℝ) / Real.log (N : ℝ) ∧ Real.log (p : ℝ) / Real.log (N : ℝ) < b := by
  rcases mem_primeBin_iff.mp hp with ⟨hpp, hlo, hhi⟩
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  constructor
  · rw [le_div_iff₀ hlogN]
    calc a * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ a) := (Real.log_rpow hN_pos a).symm
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hN_pos a) hlo
  · rw [div_lt_iff₀ hlogN]
    calc Real.log (p : ℝ) < Real.log ((N : ℝ) ^ b) := Real.log_lt_log hp_pos hhi
      _ = b * Real.log (N : ℝ) := Real.log_rpow hN_pos b

private lemma integral_one_div_eq_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (1 : ℝ) / x = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt Real.log ((1 : ℝ) / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simpa [one_div] using Real.hasDerivAt_log (by linarith [hx.1] : x ≠ 0)
  have hint : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / x) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div continuousOn_id fun x hx => by linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_div hb.ne' ha.ne']

private lemma sum_Ico_recip_pred_sub_recip_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ 1 / ((a : ℝ) - 1) := by
  have htele : ∑ n ∈ Finset.Ico a b, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
      1 / ((a : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      push_cast
      ring
  rw [htele]
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast ha.trans hab
  have hnn : 0 ≤ 1 / ((b : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
  linarith

lemma primeBin_recip_sub_log_bound {N : ℕ} {a b : ℝ}
    (hN : 2 ≤ N) (ha : 0 < a) (hab : a ≤ b) (hNa : 2 ≤ (N : ℝ) ^ a) :
    |(∑ p ∈ primeBin N a b, (1 : ℝ) / (p : ℝ)) - Real.log (b / a)| ≤
      2 * (mertensC + 1) / (a * Real.log (N : ℝ)) := by
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hpow_le : (N : ℝ) ^ a ≤ (N : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hN_gt1.le hab
  have hNb : 2 ≤ (N : ℝ) ^ b := hNa.trans hpow_le
  have hsum_sub : ∑ p ∈ primeBin N a b, (1 : ℝ) / (p : ℝ) =
      primeRecipSumLt ((N : ℝ) ^ b) - primeRecipSumLt ((N : ℝ) ^ a) := by
    unfold primeBin primeRecipSumLt
    simp only [Finset.sum_filter]
    exact Finset.sum_Ico_eq_sub (fun p => if p.Prime then (1 : ℝ) / (p : ℝ) else 0)
      (Nat.ceil_mono hpow_le)
  have hlog_Na : Real.log ((N : ℝ) ^ a) = a * Real.log (N : ℝ) := Real.log_rpow hN_pos a
  have hlog_Nb : Real.log ((N : ℝ) ^ b) = b * Real.log (N : ℝ) := Real.log_rpow hN_pos b
  have hll_sub : Real.log (Real.log ((N : ℝ) ^ b)) - Real.log (Real.log ((N : ℝ) ^ a)) =
      Real.log (b / a) := by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [hlog_Na, hlog_Nb, Real.log_mul hb.ne' hlogN.ne', Real.log_mul ha.ne' hlogN.ne',
      Real.log_div hb.ne' ha.ne']
    ring
  have hma := mertens_reciprocal_sum_lt hNa
  have hmb := mertens_reciprocal_sum_lt hNb
  rw [hlog_Na] at hma
  rw [hlog_Nb] at hmb
  have hdiff : (∑ p ∈ primeBin N a b, (1 : ℝ) / (p : ℝ)) - Real.log (b / a) =
      (primeRecipSumLt ((N : ℝ) ^ b) - (Real.log (Real.log ((N : ℝ) ^ b)) + mertensM)) -
      (primeRecipSumLt ((N : ℝ) ^ a) - (Real.log (Real.log ((N : ℝ) ^ a)) + mertensM)) := by
    rw [hsum_sub, ← hll_sub]; ring
  rw [hdiff, hlog_Na, hlog_Nb]
  have htri :
      |(primeRecipSumLt ((N : ℝ) ^ b) - (Real.log (b * Real.log (N : ℝ)) + mertensM)) -
        (primeRecipSumLt ((N : ℝ) ^ a) - (Real.log (a * Real.log (N : ℝ)) + mertensM))| ≤
      |primeRecipSumLt ((N : ℝ) ^ b) - (Real.log (b * Real.log (N : ℝ)) + mertensM)| +
      |primeRecipSumLt ((N : ℝ) ^ a) - (Real.log (a * Real.log (N : ℝ)) + mertensM)| := by
    calc _ = |(primeRecipSumLt ((N : ℝ) ^ b) - (Real.log (b * Real.log (N : ℝ)) + mertensM)) +
               -(primeRecipSumLt ((N : ℝ) ^ a) - (Real.log (a * Real.log (N : ℝ)) + mertensM))| := by
               rw [sub_eq_add_neg]
      _ ≤ _ + |-(primeRecipSumLt ((N : ℝ) ^ a) - (Real.log (a * Real.log (N : ℝ)) + mertensM))| :=
               abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have hC1 : 0 ≤ mertensC + 1 := by linarith [mertensC_pos]
  have hba : (mertensC + 1) / (b * Real.log (N : ℝ)) ≤ (mertensC + 1) / (a * Real.log (N : ℝ)) :=
    div_le_div_of_nonneg_left hC1 (mul_pos ha hlogN) (mul_le_mul_of_nonneg_right hab hlogN.le)
  have h2eq : 2 * (mertensC + 1) / (a * Real.log (N : ℝ)) =
      (mertensC + 1) / (a * Real.log (N : ℝ)) + (mertensC + 1) / (a * Real.log (N : ℝ)) := by ring
  linarith

lemma primeBin_recip_pred_sub_recip_le {N : ℕ} {a b : ℝ}
    (hN : 2 ≤ N) (hab : a ≤ b) (hNa : 2 ≤ (N : ℝ) ^ a) :
    0 ≤ (∑ p ∈ primeBin N a b, (1 : ℝ) / ((p : ℝ) - 1)) -
          (∑ p ∈ primeBin N a b, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ primeBin N a b, (1 : ℝ) / ((p : ℝ) - 1)) -
          (∑ p ∈ primeBin N a b, (1 : ℝ) / (p : ℝ)) ≤ 1 / ((N : ℝ) ^ a - 1) := by
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hpow_le : (N : ℝ) ^ a ≤ (N : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hN_gt1.le hab
  rw [← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := hNa.trans (mem_primeBin_iff.mp hp).2.1
    have hle : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  · have hsub : primeBin N a b ⊆ Finset.Ico (Nat.ceil ((N : ℝ) ^ a)) (Nat.ceil ((N : ℝ) ^ b)) :=
      Finset.filter_subset _ _
    have hca2 : 2 ≤ Nat.ceil ((N : ℝ) ^ a) := by
      have h1 : (2 : ℝ) ≤ (Nat.ceil ((N : ℝ) ^ a) : ℝ) := hNa.trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hsum_le : ∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤
        ∑ n ∈ Finset.Ico (Nat.ceil ((N : ℝ) ^ a)) (Nat.ceil ((N : ℝ) ^ b)),
          (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hca2.trans (Finset.mem_Ico.mp hn).1
      have hle : 1 / (n : ℝ) ≤ 1 / ((n : ℝ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    have htele := sum_Ico_recip_pred_sub_recip_le hca2 (Nat.ceil_mono hpow_le)
    have hceil_ge : (N : ℝ) ^ a - 1 ≤ (Nat.ceil ((N : ℝ) ^ a) : ℝ) - 1 := by
      linarith [Nat.le_ceil ((N : ℝ) ^ a)]
    have hinv : 1 / ((Nat.ceil ((N : ℝ) ^ a) : ℝ) - 1) ≤ 1 / ((N : ℝ) ^ a - 1) :=
      one_div_le_one_div_of_le (by linarith) hceil_ge
    exact hsum_le.trans (htele.trans hinv)

lemma primeBin_recip_pred_sub_log_bound {N : ℕ} {a b : ℝ}
    (hN : 2 ≤ N) (ha : 0 < a) (hab : a ≤ b) (hNa : 2 ≤ (N : ℝ) ^ a) :
    |(∑ p ∈ primeBin N a b, (1 : ℝ) / ((p : ℝ) - 1)) - Real.log (b / a)| ≤
      2 * (mertensC + 1) / (a * Real.log (N : ℝ)) + 1 / ((N : ℝ) ^ a - 1) := by
  have h1 := primeBin_recip_sub_log_bound hN ha hab hNa
  have h2 := primeBin_recip_pred_sub_recip_le hN hab hNa
  have hrew : (∑ p ∈ primeBin N a b, (1 : ℝ) / ((p : ℝ) - 1)) - Real.log (b / a) =
      ((∑ p ∈ primeBin N a b, (1 : ℝ) / (p : ℝ)) - Real.log (b / a)) +
      ((∑ p ∈ primeBin N a b, (1 : ℝ) / ((p : ℝ) - 1)) -
        (∑ p ∈ primeBin N a b, (1 : ℝ) / (p : ℝ))) := by ring
  rw [hrew]
  have htri := abs_add_le ((∑ p ∈ primeBin N a b, (1 : ℝ) / (p : ℝ)) - Real.log (b / a))
    ((∑ p ∈ primeBin N a b, (1 : ℝ) / ((p : ℝ) - 1)) - (∑ p ∈ primeBin N a b, (1 : ℝ) / (p : ℝ)))
  rw [abs_of_nonneg h2.1] at htri
  linarith

private lemma primeBin_omitted_sum_le {N d : ℕ} {a b : ℝ} (used : Finset ℕ)
    (hN : 2 ≤ N) (hd1 : 1 ≤ d) (hd30 : d ^ 30 ≤ N)
    (ha : 0 < a) (hNa : 2 ≤ (N : ℝ) ^ a) :
    ∑ p ∈ (primeBin N a b).filter (fun p => p ∈ used ∨ p ∣ N * d), (1 : ℝ) / ((p : ℝ) - 1) ≤
      ((used.card + Nat.floor (2 / a) : ℕ) : ℝ) / ((N : ℝ) ^ a - 1) := by
  set Bad := (primeBin N a b).filter (fun p => p ∈ used ∨ p ∣ N * d)
  set Dge := ((N * d).primeFactors).filter (fun p : ℕ => (N : ℝ) ^ a ≤ (p : ℝ))
  have hNd_ne : N * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hsub : Bad ⊆ used ∪ Dge := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpb, hpu | hpdvd⟩
    · exact Finset.mem_union_left _ hpu
    · refine Finset.mem_union_right _ ?_
      rcases mem_primeBin_iff.mp hpb with ⟨hpp, hlo, _⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, hNd_ne⟩, hlo⟩
  have hcard : Bad.card ≤ used.card + Nat.floor (2 / a) := by
    calc Bad.card ≤ (used ∪ Dge).card := Finset.card_le_card hsub
      _ ≤ used.card + Dge.card := Finset.card_union_le _ _
      _ ≤ used.card + Nat.floor (2 / a) :=
          Nat.add_le_add_left (card_primeFactors_ge_rpow_le hN hd1 hd30 ha le_rfl) _
  calc ∑ p ∈ Bad, (1 : ℝ) / ((p : ℝ) - 1)
      ≤ ∑ _p ∈ Bad, (1 : ℝ) / ((N : ℝ) ^ a - 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hlo : (N : ℝ) ^ a ≤ (p : ℝ) := (mem_primeBin_iff.mp (Finset.mem_filter.mp hp).1).2.1
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
    _ = (Bad.card : ℝ) / ((N : ℝ) ^ a - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ((used.card + Nat.floor (2 / a) : ℕ) : ℝ) / ((N : ℝ) ^ a - 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by linarith)

private lemma primeBin_sum_partition {N : ℕ} (hN : 2 ≤ N) {t : ℕ → ℝ}
    (ht : ∀ j : ℕ, t j ≤ t (j + 1)) (f : ℕ → ℝ) (k : ℕ) :
    ∑ p ∈ primeBin N (t 0) (t k), f p =
      ∑ j ∈ Finset.range k, ∑ p ∈ primeBin N (t j) (t (j + 1)), f p := by
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have ht_mono : Monotone t := monotone_nat_of_le_succ ht
  induction k with
  | zero =>
    unfold primeBin
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h0m : Nat.ceil ((N : ℝ) ^ t 0) ≤ Nat.ceil ((N : ℝ) ^ t m) :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN_gt1.le (ht_mono (Nat.zero_le m)))
    have hm1 : Nat.ceil ((N : ℝ) ^ t m) ≤ Nat.ceil ((N : ℝ) ^ t (m + 1)) :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN_gt1.le (ht m))
    have hunion : primeBin N (t 0) (t (m + 1)) =
        primeBin N (t 0) (t m) ∪ primeBin N (t m) (t (m + 1)) := by
      unfold primeBin
      rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico h0m hm1]
    have hdisj : Disjoint (primeBin N (t 0) (t m)) (primeBin N (t m) (t (m + 1))) := by
      unfold primeBin
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Finset.Ico_disjoint_Ico_consecutive _ _ _)
    rw [hunion, Finset.sum_union hdisj]

private lemma intervalIntegral_sum_partition {t : ℕ → ℝ} {g : ℝ → ℝ} (k : ℕ)
    (hcont : ∀ j < k, IntervalIntegrable g volume (t j) (t (j + 1))) :
    ∫ x in (t 0)..(t k), g x = ∑ j ∈ Finset.range k, ∫ x in (t j)..(t (j + 1)), g x := by
  have haux : ∀ m ≤ k,
      IntervalIntegrable g volume (t 0) (t m) ∧
        ∫ x in (t 0)..(t m), g x = ∑ j ∈ Finset.range m, ∫ x in (t j)..(t (j + 1)), g x := by
    intro m hm
    induction m with
    | zero => exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ r ih =>
      rcases ih (Nat.le_of_succ_le hm) with ⟨hi_r, heq_r⟩
      have hstep := hcont r hm
      exact ⟨hi_r.trans hstep, by
        rw [Finset.sum_range_succ, ← heq_r, intervalIntegral.integral_add_adjacent_intervals hi_r hstep]⟩
  exact (haux k le_rfl).2

/-- Uniform 1D continuous-kernel weighted prime reciprocal limit over `[N^a, N^b)`. -/
theorem primeBin_weighted_sum_uniform {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {K : Set ℝ} (hK : IsCompact K) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (K ×ˢ Set.Icc a b)) (m : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N d : ℕ, ∀ used : Finset ℕ, ∀ r ∈ K,
      N₀ ≤ N → 1 ≤ d → d ^ 30 ≤ N → used.card ≤ m →
      |(∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
          (∫ x in a..b, (1 / x) * G r x)| ≤ ε ∧
      |(∑ p ∈ (primeBinCoprime N d a b).filter (fun p => p ∉ used),
          (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
          (∫ x in a..b, (1 / x) * G r x)| ≤ ε := by
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨2, fun _ _ _ _ hr => False.elim hr⟩
  have hcomp : IsCompact (K ×ˢ Set.Icc a b) := hK.prod isCompact_Icc
  obtain ⟨B₀, hB₀⟩ := hcomp.exists_bound_of_continuousOn hG
  set B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_bd : ∀ r ∈ K, ∀ x ∈ Set.Icc a b, |G r x| ≤ B := fun r hr x hx => by
    have h1 := hB₀ (r, x) ⟨hr, hx⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (K ×ˢ Set.Icc a b) :=
    hcomp.uniformContinuousOn_of_continuous hG
  have hlog_ba_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  set ε₁ : ℝ := ε / (6 * (Real.log (b / a) + 2))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε₁ hε₁
  set M : ℕ := max 1 (Nat.ceil ((b - a) / δ) + 1)
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  set h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hM_posR
  have hh_lt_δ : h < δ := by
    have hMgt : (b - a) / δ < (M : ℝ) := by
      have h1 : Nat.ceil ((b - a) / δ) + 1 ≤ M := le_max_right _ _
      have h2 : (b - a) / δ ≤ (Nat.ceil ((b - a) / δ) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil ((b - a) / δ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h1
      linarith
    have h4 : b - a < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hMgt
    exact (div_lt_iff₀ hM_posR).mpr (by linarith)
  let t : ℕ → ℝ := fun j => a + (j : ℝ) * h
  have ht0 : t 0 = a := by simp [t]
  have htM : t M = b := by
    dsimp only [t, h]
    field_simp [hM_posR.ne']
    ring
  have ht_step : ∀ j : ℕ, t j ≤ t (j + 1) := fun j => by
    dsimp only [t]; push_cast; linarith
  have ht_mem : ∀ j : ℕ, j ≤ M → t j ∈ Set.Icc a b := fun j hj => by
    have hjR : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    constructor
    · dsimp only [t]; nlinarith
    · rw [← htM]; dsimp only [t]; nlinarith
  have ht_ge_a : ∀ j : ℕ, a ≤ t j := fun j => by
    dsimp only [t]; exact le_add_of_nonneg_right (by positivity)
  set η_bin : ℝ := min (1 / 2) (ε / (6 * (M : ℝ) * B))
  have hη_bin : 0 < η_bin := lt_min (by norm_num) (by positivity)
  set N_na : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ (a⁻¹)))
  set N_log : ℕ := Nat.ceil (Real.exp (4 * (mertensC + 1) / (a * η_bin) + 1))
  set N_pow1 : ℕ := Nat.ceil ((2 / η_bin + 2) ^ (a⁻¹))
  set N_omit : ℕ :=
    Nat.ceil ((3 * B * (((m + Nat.floor (2 / a) : ℕ) : ℝ) + 1) / ε + 2) ^ (a⁻¹))
  set N₀ : ℕ := max N_na (max N_log (max N_pow1 N_omit))
  refine ⟨N₀, fun N d used r hr hN hd1 hd30 hused => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hNa2 : 2 ≤ (N : ℝ) ^ a := by
    have h1 : (2 : ℝ) ^ (a⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_left _ _).trans hN)))
    calc (2 : ℝ) = ((2 : ℝ) ^ (a⁻¹)) ^ a := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ ha.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ a := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 ha.le
  have hbin_err : 2 * (mertensC + 1) / (a * Real.log (N : ℝ)) + 1 / ((N : ℝ) ^ a - 1) ≤ η_bin := by
    have hterm1 : 2 * (mertensC + 1) / (a * Real.log (N : ℝ)) ≤ η_bin / 2 := by
      have hNge : Real.exp (4 * (mertensC + 1) / (a * η_bin) + 1) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by
          exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
      have hlog_ge : 4 * (mertensC + 1) / (a * η_bin) + 1 ≤ Real.log (N : ℝ) := by
        calc _ = Real.log (Real.exp _) := (Real.log_exp _).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNge
      rw [div_le_iff₀ (mul_pos ha hlogN)]
      have h1 : 4 * (mertensC + 1) / (a * η_bin) * (a * (η_bin / 2)) = 2 * (mertensC + 1) := by
        field_simp [ha.ne', hη_bin.ne']; ring
      have haη : 0 < a * (η_bin / 2) := by positivity
      nlinarith
    have hterm2 : 1 / ((N : ℝ) ^ a - 1) ≤ η_bin / 2 := by
      have hbase_pos : 0 < 2 / η_bin + 2 := by positivity
      have hNge : (2 / η_bin + 2) ^ (a⁻¹) ≤ (N : ℝ) := by
        have hle : N_pow1 ≤ N :=
          (le_max_left N_pow1 N_omit).trans
            ((le_max_right N_log (max N_pow1 N_omit)).trans ((le_max_right N_na _).trans hN))
        exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
      have hNa_ge : 2 / η_bin + 2 ≤ (N : ℝ) ^ a := by
        calc 2 / η_bin + 2 = ((2 / η_bin + 2) ^ (a⁻¹)) ^ a := by
              rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ ha.ne', Real.rpow_one]
          _ ≤ (N : ℝ) ^ a := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hNge ha.le
      rw [div_le_iff₀ (by linarith)]
      have h1 : (2 / η_bin) * (η_bin / 2) = 1 := by field_simp [hη_bin.ne']
      nlinarith
    linarith
  have hη_le_half : η_bin ≤ 1 / 2 := min_le_left _ _
  have hη_le_eps : η_bin ≤ ε / (6 * (M : ℝ) * B) := min_le_right _ _
  have hosc : ∀ j < M, ∀ x ∈ Set.Icc (t j) (t (j + 1)), |G r x - G r (t j)| ≤ ε₁ := by
    intro j hj x hx
    have htj_mem : t j ∈ Set.Icc a b := ht_mem j (Nat.le_of_lt hj)
    have htj1_mem : t (j + 1) ∈ Set.Icc a b := ht_mem (j + 1) hj
    have hx_mem : x ∈ Set.Icc a b := ⟨htj_mem.1.trans hx.1, hx.2.trans htj1_mem.2⟩
    have hdist : dist (r, x) (r, t j) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have hsub : t (j + 1) - t j = h := by dsimp only [t]; push_cast; ring
      linarith [hx.2]
    exact (Real.dist_eq _ _ ▸ hδ (r, x) ⟨hr, hx_mem⟩ (r, t j) ⟨hr, htj_mem⟩ hdist).le
  set R : ℝ := ∑ j ∈ Finset.range M, G r (t j) * Real.log (t (j + 1) / t j)
  set S_mid : ℝ := ∑ j ∈ Finset.range M,
    G r (t j) * ∑ p ∈ primeBin N (t j) (t (j + 1)), (1 : ℝ) / ((p : ℝ) - 1)
  have hInt_err : |(∫ x in a..b, (1 / x) * G r x) - R| ≤ ε / 6 := by
    have hG_cont_x : ContinuousOn (fun x : ℝ => (1 / x) * G r x) (Set.Icc a b) := by
      have h1 : ContinuousOn (fun x : ℝ => (1 : ℝ) / x) (Set.Icc a b) :=
        continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le ha hx.1).ne'
      have h2 : ContinuousOn (fun x : ℝ => G r x) (Set.Icc a b) :=
        hG.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hr, hx⟩
      exact h1.mul h2
    have hpart := intervalIntegral_sum_partition (t := t) (g := fun x : ℝ => (1 / x) * G r x) M
      (fun j hj => by
        refine (hG_cont_x.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (ht_step j)]
        exact Set.Icc_subset_Icc (ht_mem j (Nat.le_of_lt hj)).1 (ht_mem (j + 1) hj).2)
    rw [ht0, htM] at hpart
    rw [hpart]
    dsimp only [R]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range M,
            ((∫ x in (t j)..(t (j + 1)), (1 / x) * G r x) - G r (t j) * Real.log (t (j + 1) / t j))|
        ≤ ∑ j ∈ Finset.range M,
            |(∫ x in (t j)..(t (j + 1)), (1 / x) * G r x) - G r (t j) * Real.log (t (j + 1) / t j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range M, ε₁ * Real.log (t (j + 1) / t j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjM : j < M := Finset.mem_range.mp hj
          have htj_pos : 0 < t j := lt_of_lt_of_le ha (ht_ge_a j)
          have hlog_int := integral_one_div_eq_log_div htj_pos (ht_step j)
          have hconst_int : G r (t j) * Real.log (t (j + 1) / t j) =
              ∫ x in (t j)..(t (j + 1)), (1 / x) * G r (t j) := by
            rw [← hlog_int, mul_comm, ← intervalIntegral.integral_mul_const]
          have hi1 : IntervalIntegrable (fun x : ℝ => (1 / x) * G r x) volume (t j) (t (j + 1)) := by
            refine (hG_cont_x.mono ?_).intervalIntegrable
            rw [Set.uIcc_of_le (ht_step j)]
            exact Set.Icc_subset_Icc (ht_mem j (Nat.le_of_lt hjM)).1 (ht_mem (j + 1) hjM).2
          have hi2 : IntervalIntegrable (fun x : ℝ => (1 / x) * G r (t j)) volume (t j) (t (j + 1)) := by
            refine (ContinuousOn.mul (continuousOn_const.div continuousOn_id fun x hx => ?_)
              continuousOn_const).intervalIntegrable
            rw [Set.uIcc_of_le (ht_step j)] at hx
            exact (lt_of_lt_of_le htj_pos hx.1).ne'
          have hi3 : IntervalIntegrable (fun x : ℝ => (1 / x) * ε₁) volume (t j) (t (j + 1)) := by
            refine (ContinuousOn.mul (continuousOn_const.div continuousOn_id fun x hx => ?_)
              continuousOn_const).intervalIntegrable
            rw [Set.uIcc_of_le (ht_step j)] at hx
            exact (lt_of_lt_of_le htj_pos hx.1).ne'
          rw [hconst_int, ← intervalIntegral.integral_sub hi1 hi2]
          calc |∫ x in (t j)..(t (j + 1)), ((1 / x) * G r x - (1 / x) * G r (t j))|
              ≤ ∫ x in (t j)..(t (j + 1)), |(1 / x) * G r x - (1 / x) * G r (t j)| :=
                intervalIntegral.abs_integral_le_integral_abs (ht_step j)
            _ ≤ ∫ x in (t j)..(t (j + 1)), (1 / x) * ε₁ := by
                refine intervalIntegral.integral_mono_on (ht_step j) (hi1.sub hi2).abs hi3 fun x hx => ?_
                have hx_pos : 0 < x := lt_of_lt_of_le htj_pos hx.1
                rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hx_pos)]
                exact mul_le_mul_of_nonneg_left (hosc j hjM x hx) (one_div_pos.mpr hx_pos).le
            _ = ε₁ * Real.log (t (j + 1) / t j) := by
                rw [intervalIntegral.integral_mul_const, hlog_int, mul_comm]
      _ = ε₁ * ∑ j ∈ Finset.range M, Real.log (t (j + 1) / t j) := (Finset.mul_sum _ _ _).symm
      _ = ε₁ * Real.log (b / a) := by
          congr 1
          have hlog_sum : ∀ k : ℕ,
              ∑ j ∈ Finset.range k, Real.log (t (j + 1) / t j) = Real.log (t k / t 0) := by
            intro k
            induction k with
            | zero => simp
            | succ q ihq =>
              rw [Finset.sum_range_succ, ihq]
              have h0 : 0 < t 0 := lt_of_lt_of_le ha (ht_ge_a 0)
              have hq : 0 < t q := lt_of_lt_of_le ha (ht_ge_a q)
              have hq1 : 0 < t (q + 1) := lt_of_lt_of_le ha (ht_ge_a (q + 1))
              rw [← Real.log_mul (div_pos hq h0).ne' (div_pos hq1 hq).ne']
              congr 1; field_simp [h0.ne', hq.ne']
          rw [hlog_sum M, ht0, htM]
      _ ≤ ε / 6 := by
          dsimp only [ε₁]
          have h1 : Real.log (b / a) ≤ Real.log (b / a) + 2 := by linarith
          have h2 : ε / (6 * (Real.log (b / a) + 2)) * Real.log (b / a) ≤
              ε / (6 * (Real.log (b / a) + 2)) * (Real.log (b / a) + 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          refine h2.trans_eq ?_
          field_simp [show (Real.log (b / a) + 2) ≠ 0 by linarith]
  have hDisc_osc :
      |(∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) - S_mid| ≤
        ε / 6 := by
    have hpart := primeBin_sum_partition hN2 ht_step
      (fun p => (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) M
    rw [ht0, htM] at hpart
    rw [hpart]
    dsimp only [S_mid]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range M,
            ((∑ p ∈ primeBin N (t j) (t (j + 1)),
                (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
              G r (t j) * ∑ p ∈ primeBin N (t j) (t (j + 1)), (1 : ℝ) / ((p : ℝ) - 1))|
        ≤ ∑ j ∈ Finset.range M,
            |(∑ p ∈ primeBin N (t j) (t (j + 1)),
                (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
              G r (t j) * ∑ p ∈ primeBin N (t j) (t (j + 1)), (1 : ℝ) / ((p : ℝ) - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range M,
            ε₁ * ∑ p ∈ primeBin N (t j) (t (j + 1)), (1 : ℝ) / ((p : ℝ) - 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjM : j < M := Finset.mem_range.mp hj
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            have := (mem_primeBin_iff.mp hp).2.1
            have hpow : (N : ℝ) ^ a ≤ (N : ℝ) ^ t j :=
              Real.rpow_le_rpow_of_exponent_le hN_gt1.le (ht_ge_a j)
            linarith
          have hpos : 0 < 1 / ((p : ℝ) - 1) := one_div_pos.mpr (by linarith)
          have hlogp := log_div_log_mem_Ico_of_mem_primeBin hN2 hp
          have hsub : (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ)) -
              G r (t j) * (1 / ((p : ℝ) - 1)) =
              (1 / ((p : ℝ) - 1)) * (G r (Real.log (p : ℝ) / Real.log (N : ℝ)) - G r (t j)) := by ring
          rw [hsub, abs_mul, abs_of_pos hpos, mul_comm ε₁]
          exact mul_le_mul_of_nonneg_left (hosc j hjM _ ⟨hlogp.1, hlogp.2.le⟩) hpos.le
      _ = ε₁ * ∑ p ∈ primeBin N a b, (1 : ℝ) / ((p : ℝ) - 1) := by
          rw [← Finset.mul_sum, ← primeBin_sum_partition hN2 ht_step (fun p => (1 : ℝ) / ((p : ℝ) - 1)) M,
            ht0, htM]
      _ ≤ ε₁ * (Real.log (b / a) + 2) := by
          have hbd := primeBin_recip_pred_sub_log_bound hN2 ha hab.le hNa2
          have hle := (abs_le.mp hbd).2
          exact mul_le_mul_of_nonneg_left (by linarith) hε₁.le
      _ = ε / 6 := by
          dsimp only [ε₁]
          field_simp [show (Real.log (b / a) + 2) ≠ 0 by linarith]
  have hMid_err : |S_mid - R| ≤ ε / 6 := by
    dsimp only [S_mid, R]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range M,
            ((G r (t j) * ∑ p ∈ primeBin N (t j) (t (j + 1)), (1 : ℝ) / ((p : ℝ) - 1)) -
              G r (t j) * Real.log (t (j + 1) / t j))|
        ≤ ∑ j ∈ Finset.range M,
            |(G r (t j) * ∑ p ∈ primeBin N (t j) (t (j + 1)), (1 : ℝ) / ((p : ℝ) - 1)) -
              G r (t j) * Real.log (t (j + 1) / t j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range M, B * η_bin := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjM : j < M := Finset.mem_range.mp hj
          have htj_pos : 0 < t j := lt_of_lt_of_le ha (ht_ge_a j)
          have hNtj : 2 ≤ (N : ℝ) ^ t j :=
            hNa2.trans (Real.rpow_le_rpow_of_exponent_le hN_gt1.le (ht_ge_a j))
          have hbd := primeBin_recip_pred_sub_log_bound hN2 htj_pos (ht_step j) hNtj
          have hmono1 : 2 * (mertensC + 1) / (t j * Real.log (N : ℝ)) ≤
              2 * (mertensC + 1) / (a * Real.log (N : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith [mertensC_pos]) (mul_pos ha hlogN)
              (mul_le_mul_of_nonneg_right (ht_ge_a j) hlogN.le)
          have hmono2 : 1 / ((N : ℝ) ^ t j - 1) ≤ 1 / ((N : ℝ) ^ a - 1) :=
            one_div_le_one_div_of_le (by linarith)
              (by linarith [Real.rpow_le_rpow_of_exponent_le hN_gt1.le (ht_ge_a j)])
          rw [← mul_sub, abs_mul]
          exact mul_le_mul (hG_bd r hr (t j) (ht_mem j (Nat.le_of_lt hjM)))
            (hbd.trans (by linarith)) (abs_nonneg _) hB_pos.le
      _ = (M : ℝ) * (B * η_bin) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ε / 6 := by
          have h1 : (M : ℝ) * (B * η_bin) ≤ (M : ℝ) * (B * (ε / (6 * (M : ℝ) * B))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_le_eps hB_pos.le) hM_posR.le
          refine h1.trans_eq ?_
          field_simp [hM_posR.ne', hB_pos.ne']
  have hFull_err :
      |(∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
          (∫ x in a..b, (1 / x) * G r x)| ≤ ε / 2 := by
    have hsplit : (∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
        (∫ x in a..b, (1 / x) * G r x) =
        ((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) - S_mid) +
        (S_mid - R) - ((∫ x in a..b, (1 / x) * G r x) - R) := by ring
    rw [hsplit]
    have ht1 : |(((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) - S_mid) +
        (S_mid - R)) - ((∫ x in a..b, (1 / x) * G r x) - R)| ≤
        |((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) - S_mid) +
        (S_mid - R)| + |(∫ x in a..b, (1 / x) * G r x) - R| := by
      calc _ = |(((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) - S_mid) +
                  (S_mid - R)) + -((∫ x in a..b, (1 / x) * G r x) - R)| := by rw [sub_eq_add_neg]
        _ ≤ _ + |-((∫ x in a..b, (1 / x) * G r x) - R)| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have ht2 := abs_add_le
      ((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) - S_mid)
      (S_mid - R)
    linarith
  have hOmit_err :
      |(∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
        (∑ p ∈ (primeBinCoprime N d a b).filter (fun p => p ∉ used),
          (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ)))| ≤ ε / 2 := by
    set Good := (primeBinCoprime N d a b).filter (fun p => p ∉ used)
    set Bad := (primeBin N a b).filter (fun p => p ∈ used ∨ p ∣ N * d)
    have hunion : primeBin N a b = Good ∪ Bad := by
      ext p
      simp only [Good, Bad, primeBinCoprime, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Good, Bad, primeBinCoprime, Finset.mem_filter] at h1 h2
      tauto
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    calc |∑ p ∈ Bad, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))|
        ≤ ∑ p ∈ Bad, |(1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Bad, (1 / ((p : ℝ) - 1)) * B := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpb : p ∈ primeBin N a b := (Finset.mem_filter.mp hp).1
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := hNa2.trans (mem_primeBin_iff.mp hpb).2.1
          have hpos : 0 < 1 / ((p : ℝ) - 1) := one_div_pos.mpr (by linarith)
          have hlogp := log_div_log_mem_Ico_of_mem_primeBin hN2 hpb
          rw [abs_mul, abs_of_pos hpos]
          exact mul_le_mul_of_nonneg_left (hG_bd r hr _ ⟨hlogp.1, hlogp.2.le⟩) hpos.le
      _ = B * ∑ p ∈ Bad, (1 : ℝ) / ((p : ℝ) - 1) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ B * (((used.card + Nat.floor (2 / a) : ℕ) : ℝ) / ((N : ℝ) ^ a - 1)) :=
          mul_le_mul_of_nonneg_left (primeBin_omitted_sum_le used hN2 hd1 hd30 ha hNa2) hB_pos.le
      _ ≤ B * ((((m + Nat.floor (2 / a) : ℕ) : ℝ) + 1) / ((N : ℝ) ^ a - 1)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by linarith)) hB_pos.le
          have hcard : used.card + Nat.floor (2 / a) ≤ m + Nat.floor (2 / a) :=
            Nat.add_le_add_right hused _
          have hR : ((used.card + Nat.floor (2 / a) : ℕ) : ℝ) ≤ ((m + Nat.floor (2 / a) : ℕ) : ℝ) := by
            exact_mod_cast hcard
          linarith
      _ ≤ ε / 2 := by
          set C_om : ℝ := (((m + Nat.floor (2 / a) : ℕ) : ℝ) + 1)
          have hC_pos : 0 < C_om := by dsimp [C_om]; positivity
          have hbase_pos : 0 < 3 * B * C_om / ε + 2 := by positivity
          have hNge : (3 * B * C_om / ε + 2) ^ (a⁻¹) ≤ (N : ℝ) := by
            have hle : N_omit ≤ N :=
              (le_max_right N_pow1 N_omit).trans
                ((le_max_right N_log (max N_pow1 N_omit)).trans ((le_max_right N_na _).trans hN))
            exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
          have hNa_ge : 3 * B * C_om / ε + 2 ≤ (N : ℝ) ^ a := by
            calc 3 * B * C_om / ε + 2 = ((3 * B * C_om / ε + 2) ^ (a⁻¹)) ^ a := by
                  rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ ha.ne', Real.rpow_one]
              _ ≤ (N : ℝ) ^ a := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hNge ha.le
          rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
          have h1 : (3 * B * C_om / ε) * (ε / 2) = (3 / 2) * (B * C_om) := by
            field_simp [hε.ne']
          nlinarith
  refine ⟨hFull_err.trans (by linarith), ?_⟩
  have hsub :
      (∑ p ∈ (primeBinCoprime N d a b).filter (fun p => p ∉ used),
          (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
        (∫ x in a..b, (1 / x) * G r x) =
      ((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
        (∫ x in a..b, (1 / x) * G r x)) -
      ((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
        (∑ p ∈ (primeBinCoprime N d a b).filter (fun p => p ∉ used),
          (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ)))) := by ring
  rw [hsub]
  have htri :
      |((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
        (∫ x in a..b, (1 / x) * G r x)) -
       ((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
        (∑ p ∈ (primeBinCoprime N d a b).filter (fun p => p ∉ used),
          (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))))| ≤
      |(∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
        (∫ x in a..b, (1 / x) * G r x)| +
      |(∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
        (∑ p ∈ (primeBinCoprime N d a b).filter (fun p => p ∉ used),
          (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ)))| := by
    calc _ = |((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
                (∫ x in a..b, (1 / x) * G r x)) +
              -((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
                (∑ p ∈ (primeBinCoprime N d a b).filter (fun p => p ∉ used),
                  (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))))| := by
              rw [sub_eq_add_neg]
      _ ≤ _ + |-((∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))) -
                (∑ p ∈ (primeBinCoprime N d a b).filter (fun p => p ∉ used),
                  (1 / ((p : ℝ) - 1)) * G r (Real.log (p : ℝ) / Real.log (N : ℝ))))| :=
              abs_add_le _ _
      _ = _ := by rw [abs_neg]
  linarith

private lemma continuousOn_log_conv_step {a b L R : ℝ} (ha : 0 < a) (hab : a < b)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Set.Icc (L - b) (R - a))) :
    ContinuousOn (fun r : ℝ => ∫ x in a..b, (1 / x) * H (r - x)) (Set.Icc L R) := by
  rw [Metric.continuousOn_iff]
  intro r₀ hr₀ ε hε
  have hlog_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have huc : UniformContinuousOn H (Set.Icc (L - b) (R - a)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hH
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (Real.log (b / a) + 1)) (by positivity)
  refine ⟨δ, hδ_pos, fun r hr hdist => ?_⟩
  have hi : ∀ u ∈ Set.Icc L R,
      IntervalIntegrable (fun x : ℝ => (1 / x) * H (u - x)) volume a b := by
    intro u hu
    refine (ContinuousOn.mul (continuousOn_const.div continuousOn_id fun x hx => ?_) ?_).intervalIntegrable
    · rw [Set.uIcc_of_le hab.le] at hx; exact (lt_of_lt_of_le ha hx.1).ne'
    · rw [Set.uIcc_of_le hab.le]
      exact hH.comp (continuousOn_const.sub continuousOn_id) fun x hx =>
        ⟨by linarith [hu.1, hx.2], by linarith [hu.2, hx.1]⟩
  have hi_inv : IntervalIntegrable (fun x : ℝ => (1 / x) * (ε / (Real.log (b / a) + 1))) volume a b := by
    refine (ContinuousOn.mul (continuousOn_const.div continuousOn_id fun x hx => ?_)
      continuousOn_const).intervalIntegrable
    rw [Set.uIcc_of_le hab.le] at hx; exact (lt_of_lt_of_le ha hx.1).ne'
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hi r hr) (hi r₀ hr₀)]
  calc |∫ x in a..b, ((1 / x) * H (r - x) - (1 / x) * H (r₀ - x))|
      ≤ ∫ x in a..b, |(1 / x) * H (r - x) - (1 / x) * H (r₀ - x)| :=
        intervalIntegral.abs_integral_le_integral_abs hab.le
    _ ≤ ∫ x in a..b, (1 / x) * (ε / (Real.log (b / a) + 1)) := by
        refine intervalIntegral.integral_mono_on hab.le ((hi r hr).sub (hi r₀ hr₀)).abs hi_inv fun x hx => ?_
        have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
        rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hx_pos)]
        have hmem1 : r - x ∈ Set.Icc (L - b) (R - a) := ⟨by linarith [hr.1, hx.2], by linarith [hr.2, hx.1]⟩
        have hmem2 : r₀ - x ∈ Set.Icc (L - b) (R - a) := ⟨by linarith [hr₀.1, hx.2], by linarith [hr₀.2, hx.1]⟩
        have hdx : dist (r - x) (r₀ - x) < δ := by
          rw [Real.dist_eq] at hdist ⊢
          have : (r - x) - (r₀ - x) = r - r₀ := by ring
          rw [this]; exact hdist
        have hHdiff := hδ (r - x) hmem1 (r₀ - x) hmem2 hdx
        rw [Real.dist_eq] at hHdiff
        exact mul_le_mul_of_nonneg_left hHdiff.le (one_div_pos.mpr hx_pos).le
    _ = Real.log (b / a) * (ε / (Real.log (b / a) + 1)) := by
        rw [intervalIntegral.integral_mul_const, integral_one_div_eq_log_div ha hab.le]
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
        nlinarith

lemma continuousOn_iterLogIntegral :
    ∀ (boxes : List (ℝ × ℝ)) (L R : ℝ) {Φ : ℝ → ℝ},
      (∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2) →
      ContinuousOn Φ (Set.Icc (L - (boxes.map Prod.snd).sum) (R - (boxes.map Prod.fst).sum)) →
      ContinuousOn (iterLogIntegral Φ boxes) (Set.Icc L R)
  | [], L, R, Φ, _, hΦ => by
    simpa [iterLogIntegral] using hΦ
  | (a, b) :: rest, L, R, Φ, hboxes, hΦ => by
    have hab := hboxes (a, b) (by simp)
    have hrest : ∀ ab ∈ rest, 0 < ab.1 ∧ ab.1 < ab.2 := fun ab hab' => hboxes ab (by simp [hab'])
    have hΦ' : ContinuousOn Φ
        (Set.Icc ((L - b) - (rest.map Prod.snd).sum) ((R - a) - (rest.map Prod.fst).sum)) := by
      have h1 : (L - b) - (rest.map Prod.snd).sum = L - (((a, b) :: rest).map Prod.snd).sum := by
        simp; ring
      have h2 : (R - a) - (rest.map Prod.fst).sum = R - (((a, b) :: rest).map Prod.fst).sum := by
        simp; ring
      rw [h1, h2]
      exact hΦ
    have ih := continuousOn_iterLogIntegral rest (L - b) (R - a) hrest hΦ'
    exact continuousOn_log_conv_step hab.1 hab.2 ih

/-- General multi-dimensional continuous-kernel prime reciprocal box integral theorem. -/
theorem prime_reciprocal_box_integral_weighted :
    ∀ (boxes : List (ℝ × ℝ)) (L R : ℝ) {Φ : ℝ → ℝ},
      (∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2) →
      ContinuousOn Φ (Set.Icc (L - (boxes.map Prod.snd).sum) (R - (boxes.map Prod.fst).sum)) →
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, ∀ N d : ℕ, ∀ used : Finset ℕ, ∀ rem ∈ Set.Icc L R,
        N₀ ≤ N → 1 ≤ d → d ^ 30 ≤ N → used.card ≤ m →
        |primeIterSumFull N Φ boxes rem - iterLogIntegral Φ boxes rem| ≤ ε ∧
        |primeIterSum N d Φ boxes used rem - iterLogIntegral Φ boxes rem| ≤ ε
  | [], L, R, Φ, _, _, _, ε, hε =>
      ⟨2, fun _ _ _ _ _ _ _ _ _ => by simp [primeIterSumFull, primeIterSum, iterLogIntegral, hε.le]⟩
  | (a, b) :: rest, L, R, Φ, hboxes, hΦ, m, ε, hε => by
    have hab := hboxes (a, b) (by simp)
    have ha : 0 < a := hab.1
    have hab_lt : a < b := hab.2
    have hrest : ∀ ab ∈ rest, 0 < ab.1 ∧ ab.1 < ab.2 := fun ab hab' => hboxes ab (by simp [hab'])
    have hΦ' : ContinuousOn Φ
        (Set.Icc ((L - b) - (rest.map Prod.snd).sum) ((R - a) - (rest.map Prod.fst).sum)) := by
      have h1 : (L - b) - (rest.map Prod.snd).sum = L - (((a, b) :: rest).map Prod.snd).sum := by
        simp; ring
      have h2 : (R - a) - (rest.map Prod.fst).sum = R - (((a, b) :: rest).map Prod.fst).sum := by
        simp; ring
      rw [h1, h2]
      exact hΦ
    have hH_cont : ContinuousOn (iterLogIntegral Φ rest) (Set.Icc (L - b) (R - a)) :=
      continuousOn_iterLogIntegral rest (L - b) (R - a) hrest hΦ'
    have hG_cont : ContinuousOn (fun p : ℝ × ℝ => iterLogIntegral Φ rest (p.1 - p.2))
        (Set.Icc L R ×ˢ Set.Icc a b) :=
      hH_cont.comp (continuousOn_fst.sub continuousOn_snd) fun p hp =>
        ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩
    have hlog_ba_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab_lt)
    set ε_inner : ℝ := ε / (2 * (Real.log (b / a) + 2))
    have hε_inner : 0 < ε_inner := by positivity
    obtain ⟨N₁, hN₁⟩ := prime_reciprocal_box_integral_weighted rest (L - b) (R - a) hrest hΦ'
      (m + 1) ε_inner hε_inner
    obtain ⟨N₂, hN₂⟩ := primeBin_weighted_sum_uniform (G := fun r x => iterLogIntegral Φ rest (r - x))
      ha hab_lt isCompact_Icc hG_cont m (ε / 2) (half_pos hε)
    -- Also ensure `∑_{p ∈ primeBin N a b} 1/(p-1) ≤ log (b/a) + 2` for `N ≥ N₃`.
    set N₃ : ℕ := max (max 2 (Nat.ceil ((2 : ℝ) ^ (a⁻¹))))
      (max (Nat.ceil (Real.exp (4 * (mertensC + 1) / a + 1))) (Nat.ceil ((4 : ℝ) ^ (a⁻¹))))
    refine ⟨max N₁ (max N₂ N₃), fun N d used rem hrem hN hd1 hd30 hused => ?_⟩
    have hN_1 : N₁ ≤ N := (le_max_left _ _).trans hN
    have hN_2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hN_3 : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have hN2_le : 2 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN_3)
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
    have hNa2 : 2 ≤ (N : ℝ) ^ a := by
      have h1 : (2 : ℝ) ^ (a⁻¹) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_left _ _).trans hN_3)))
      calc (2 : ℝ) = ((2 : ℝ) ^ (a⁻¹)) ^ a := by
            rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ ha.ne', Real.rpow_one]
        _ ≤ (N : ℝ) ^ a := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 ha.le
    have hbin_mass_le : ∑ p ∈ primeBin N a b, (1 : ℝ) / ((p : ℝ) - 1) ≤ Real.log (b / a) + 2 := by
      have hbd := primeBin_recip_pred_sub_log_bound hN2_le ha hab_lt.le hNa2
      have hle := (abs_le.mp hbd).2
      have h1 : 2 * (mertensC + 1) / (a * Real.log (N : ℝ)) ≤ 1 := by
        have hNge : Real.exp (4 * (mertensC + 1) / a + 1) ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by
            exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hN_3)))
        have hlog_ge : 4 * (mertensC + 1) / a + 1 ≤ Real.log (N : ℝ) := by
          calc _ = Real.log (Real.exp _) := (Real.log_exp _).symm
            _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNge
        rw [div_le_iff₀ (mul_pos ha hlogN), one_mul]
        have hmul : (4 * (mertensC + 1) / a) * a = 4 * (mertensC + 1) := by field_simp [ha.ne']
        have hmC : 0 < mertensC + 1 := by linarith [mertensC_pos]
        nlinarith
      have h2 : 1 / ((N : ℝ) ^ a - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    have houter := hN₂ N d used rem hrem hN_2 hd1 hd30 hused
    constructor
    · -- Full sum
      simp only [primeIterSumFull, iterLogIntegral]
      set A := ∑ p ∈ primeBin N a b,
        (1 / ((p : ℝ) - 1)) * primeIterSumFull N Φ rest (rem - Real.log (p : ℝ) / Real.log (N : ℝ))
      set Bsum := ∑ p ∈ primeBin N a b,
        (1 / ((p : ℝ) - 1)) * iterLogIntegral Φ rest (rem - Real.log (p : ℝ) / Real.log (N : ℝ))
      set I := ∫ x in a..b, (1 / x) * iterLogIntegral Φ rest (rem - x)
      have hAB : |A - Bsum| ≤ ε / 2 := by
        dsimp only [A, Bsum]
        rw [← Finset.sum_sub_distrib]
        calc |∑ p ∈ primeBin N a b,
                ((1 / ((p : ℝ) - 1)) * primeIterSumFull N Φ rest (rem - Real.log (p : ℝ) / Real.log (N : ℝ)) -
                 (1 / ((p : ℝ) - 1)) * iterLogIntegral Φ rest (rem - Real.log (p : ℝ) / Real.log (N : ℝ)))|
            ≤ ∑ p ∈ primeBin N a b,
                |(1 / ((p : ℝ) - 1)) * primeIterSumFull N Φ rest (rem - Real.log (p : ℝ) / Real.log (N : ℝ)) -
                 (1 / ((p : ℝ) - 1)) * iterLogIntegral Φ rest (rem - Real.log (p : ℝ) / Real.log (N : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ primeBin N a b, (1 / ((p : ℝ) - 1)) * ε_inner := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := hNa2.trans (mem_primeBin_iff.mp hp).2.1
              have hpos : 0 < 1 / ((p : ℝ) - 1) := one_div_pos.mpr (by linarith)
              have hlogp := log_div_log_mem_Ico_of_mem_primeBin hN2_le hp
              have hrem' : rem - Real.log (p : ℝ) / Real.log (N : ℝ) ∈ Set.Icc (L - b) (R - a) :=
                ⟨by linarith [hrem.1, hlogp.2], by linarith [hrem.2, hlogp.1]⟩
              have hih := (hN₁ N d (insert p used) _ hrem' hN_1 hd1 hd30
                ((Finset.card_insert_le p used).trans (Nat.add_le_add_right hused 1))).1
              rw [← mul_sub, abs_mul, abs_of_pos hpos]
              exact mul_le_mul_of_nonneg_left hih hpos.le
          _ = (∑ p ∈ primeBin N a b, (1 : ℝ) / ((p : ℝ) - 1)) * ε_inner := (Finset.sum_mul _ _ _).symm
          _ ≤ (Real.log (b / a) + 2) * ε_inner :=
              mul_le_mul_of_nonneg_right hbin_mass_le hε_inner.le
          _ = ε / 2 := by
              dsimp only [ε_inner]
              field_simp [show (Real.log (b / a) + 2) ≠ 0 by linarith]
      have htri : |A - I| ≤ |A - Bsum| + |Bsum - I| := by
        calc |A - I| = |(A - Bsum) + (Bsum - I)| := by ring_nf
          _ ≤ |A - Bsum| + |Bsum - I| := abs_add_le _ _
      linarith [houter.1]
    · -- Coprime + distinct sum
      simp only [primeIterSum, iterLogIntegral]
      set Sfilt := (primeBinCoprime N d a b).filter (fun p => p ∉ used)
      set A := ∑ p ∈ Sfilt,
        (1 / ((p : ℝ) - 1)) *
          primeIterSum N d Φ rest (insert p used) (rem - Real.log (p : ℝ) / Real.log (N : ℝ))
      set Bsum := ∑ p ∈ Sfilt,
        (1 / ((p : ℝ) - 1)) * iterLogIntegral Φ rest (rem - Real.log (p : ℝ) / Real.log (N : ℝ))
      set I := ∫ x in a..b, (1 / x) * iterLogIntegral Φ rest (rem - x)
      have hsub_bin : Sfilt ⊆ primeBin N a b :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hfilt_mass_le : ∑ p ∈ Sfilt, (1 : ℝ) / ((p : ℝ) - 1) ≤ Real.log (b / a) + 2 := by
        have h1 : ∑ p ∈ Sfilt, (1 : ℝ) / ((p : ℝ) - 1) ≤
            ∑ p ∈ primeBin N a b, (1 : ℝ) / ((p : ℝ) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_bin fun p hp _ => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := hNa2.trans (mem_primeBin_iff.mp hp).2.1
            exact one_div_nonneg.mpr (by linarith)
        exact h1.trans hbin_mass_le
      have hAB : |A - Bsum| ≤ ε / 2 := by
        dsimp only [A, Bsum]
        rw [← Finset.sum_sub_distrib]
        calc |∑ p ∈ Sfilt,
                ((1 / ((p : ℝ) - 1)) *
                  primeIterSum N d Φ rest (insert p used) (rem - Real.log (p : ℝ) / Real.log (N : ℝ)) -
                 (1 / ((p : ℝ) - 1)) * iterLogIntegral Φ rest (rem - Real.log (p : ℝ) / Real.log (N : ℝ)))|
            ≤ ∑ p ∈ Sfilt,
                |(1 / ((p : ℝ) - 1)) *
                  primeIterSum N d Φ rest (insert p used) (rem - Real.log (p : ℝ) / Real.log (N : ℝ)) -
                 (1 / ((p : ℝ) - 1)) * iterLogIntegral Φ rest (rem - Real.log (p : ℝ) / Real.log (N : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ Sfilt, (1 / ((p : ℝ) - 1)) * ε_inner := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpb : p ∈ primeBin N a b := hsub_bin hp
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := hNa2.trans (mem_primeBin_iff.mp hpb).2.1
              have hpos : 0 < 1 / ((p : ℝ) - 1) := one_div_pos.mpr (by linarith)
              have hlogp := log_div_log_mem_Ico_of_mem_primeBin hN2_le hpb
              have hrem' : rem - Real.log (p : ℝ) / Real.log (N : ℝ) ∈ Set.Icc (L - b) (R - a) :=
                ⟨by linarith [hrem.1, hlogp.2], by linarith [hrem.2, hlogp.1]⟩
              have hih := (hN₁ N d (insert p used) _ hrem' hN_1 hd1 hd30
                ((Finset.card_insert_le p used).trans (Nat.add_le_add_right hused 1))).2
              rw [← mul_sub, abs_mul, abs_of_pos hpos]
              exact mul_le_mul_of_nonneg_left hih hpos.le
          _ = (∑ p ∈ Sfilt, (1 : ℝ) / ((p : ℝ) - 1)) * ε_inner := (Finset.sum_mul _ _ _).symm
          _ ≤ (Real.log (b / a) + 2) * ε_inner :=
              mul_le_mul_of_nonneg_right hfilt_mass_le hε_inner.le
          _ = ε / 2 := by
              dsimp only [ε_inner]
              field_simp [show (Real.log (b / a) + 2) ≠ 0 by linarith]
      have htri : |A - I| ≤ |A - Bsum| + |Bsum - I| := by
        calc |A - I| = |(A - Bsum) + (Bsum - I)| := by ring_nf
          _ ≤ |A - Bsum| + |Bsum - I| := abs_add_le _ _
      linarith [houter.2]

theorem iterLogIntegral_const_one :
    ∀ (boxes : List (ℝ × ℝ)) (rem : ℝ),
      iterLogIntegral (fun _ => (1 : ℝ)) boxes rem =
        (boxes.map (fun ab => ∫ x in ab.1..ab.2, (1 : ℝ) / x)).prod
  | [], _ => by simp [iterLogIntegral]
  | (a, b) :: rest, rem => by
    simp only [iterLogIntegral, List.map_cons, List.prod_cons]
    have hcongr : ∫ x in a..b, (1 / x) * iterLogIntegral (fun _ => (1 : ℝ)) rest (rem - x) =
        ∫ x in a..b, (1 / x) * (rest.map (fun ab => ∫ u in ab.1..ab.2, (1 : ℝ) / u)).prod := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [iterLogIntegral_const_one rest (rem - x)]
    rw [hcongr, intervalIntegral.integral_mul_const]

/-- Required Theorem 5: Unweighted prime reciprocal box integral (both full and coprime/distinct). -/
theorem prime_reciprocal_box_integral (boxes : List (ℝ × ℝ))
    (hboxes : ∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N d : ℕ,
      N₀ ≤ N → 1 ≤ d → d ^ 30 ≤ N →
      |primeIterSumFull N (fun _ => 1) boxes 0 -
          (boxes.map (fun ab => ∫ x in ab.1..ab.2, (1 : ℝ) / x)).prod| ≤ ε ∧
      |primeIterSum N d (fun _ => 1) boxes ∅ 0 -
          (boxes.map (fun ab => ∫ x in ab.1..ab.2, (1 : ℝ) / x)).prod| ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := prime_reciprocal_box_integral_weighted boxes 0 0 (Φ := fun _ => (1 : ℝ))
    hboxes continuousOn_const 0 ε hε
  refine ⟨N₀, fun N d hN hd1 hd30 => ?_⟩
  have h := hN₀ N d ∅ 0 ⟨le_rfl, le_rfl⟩ hN hd1 hd30 (by simp)
  simpa [iterLogIntegral_const_one] using h

theorem directIterIntegral_eq_iterLogIntegral (q : ℕ) (isLower : Bool) :
    ∀ (ids : List ℕ) (rem : ℝ),
      BjsBridge.directIterIntegral q isLower ids rem =
        iterLogIntegral (BjsBridge.directKernel q isLower)
          (ids.map (fun i => (ChenCore.cutR i, ChenCore.cutR (i + 1)))) rem
  | [], _ => rfl
  | i :: rest, rem => by
    simp only [BjsBridge.directIterIntegral, List.map_cons, iterLogIntegral]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [directIterIntegral_eq_iterLogIntegral q isLower rest (rem - x)]

lemma directKernel_continuousOn_Ioi (q : ℕ) (isLower : Bool) :
    ContinuousOn (BjsBridge.directKernel q isLower) (Set.Ioi 0) := by
  unfold BjsBridge.directKernel
  have hq : 0 < ChenCore.cutR q := ChenCore.cutR_pos q
  have hdiv : ContinuousOn (fun rem : ℝ => rem / ChenCore.cutR q) (Set.Ioi 0) :=
    continuousOn_id.div_const _
  have hmaps : Set.MapsTo (fun rem : ℝ => rem / ChenCore.cutR q) (Set.Ioi 0) (Set.Ioi 0) :=
    fun rem hrem => div_pos hrem hq
  have hu : ContinuousOn
      (fun rem : ℝ => if isLower then BjsBridge.u_f (rem / ChenCore.cutR q)
        else BjsBridge.u_F (rem / ChenCore.cutR q)) (Set.Ioi 0) := by
    cases isLower
    · exact BjsBridge.u_F_continuousOn.comp hdiv hmaps
    · exact BjsBridge.u_f_continuousOn.comp hdiv hmaps
  exact (continuousOn_const.mul hu).div continuousOn_id fun rem hrem => ne_of_gt hrem

/-- Specialization of `prime_reciprocal_box_integral_weighted` directly matching
`BjsBridge.directIterIntegral` for all direct Chen sieve rows (`u_f` / `u_F` kernels). -/
theorem prime_directIterSum_tendsto (q : ℕ) (isLower : Bool) (ids : List ℕ)
    (hids : ∀ i ∈ ids, i < 9)
    (hrem_pos : 0 < ChenCore.θ - (ids.map (fun i => ChenCore.cutR (i + 1))).sum) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N d : ℕ,
      N₀ ≤ N → 1 ≤ d → d ^ 30 ≤ N →
      |primeIterSum N d (BjsBridge.directKernel q isLower)
          (ids.map (fun i => (ChenCore.cutR i, ChenCore.cutR (i + 1)))) ∅ ChenCore.θ -
        BjsBridge.directIterIntegral q isLower ids ChenCore.θ| ≤ ε := by
  intro ε hε
  set boxes := ids.map (fun i => (ChenCore.cutR i, ChenCore.cutR (i + 1)))
  have hboxes : ∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2 := by
    intro ab hab
    rcases List.mem_map.mp hab with ⟨i, hi, rfl⟩
    exact ⟨ChenCore.cutR_pos i, ChenCore.cutR_lt_succ (hids i hi)⟩
  have hsub : Set.Icc (ChenCore.θ - (boxes.map Prod.snd).sum)
      (ChenCore.θ - (boxes.map Prod.fst).sum) ⊆ Set.Ioi 0 := by
    intro x hx
    have hmap : boxes.map Prod.snd = ids.map (fun i => ChenCore.cutR (i + 1)) := by
      simp [boxes, Function.comp_def]
    rw [hmap] at hx
    exact lt_of_lt_of_le hrem_pos hx.1
  have hcont : ContinuousOn (BjsBridge.directKernel q isLower)
      (Set.Icc (ChenCore.θ - (boxes.map Prod.snd).sum) (ChenCore.θ - (boxes.map Prod.fst).sum)) :=
    (directKernel_continuousOn_Ioi q isLower).mono hsub
  obtain ⟨N₀, hN₀⟩ := prime_reciprocal_box_integral_weighted boxes ChenCore.θ ChenCore.θ
    hboxes hcont 0 ε hε
  refine ⟨N₀, fun N d hN hd1 hd30 => ?_⟩
  rw [directIterIntegral_eq_iterLogIntegral]
  exact (hN₀ N d ∅ ChenCore.θ ⟨le_rfl, le_rfl⟩ hN hd1 hd30 (by simp)).2

end ChenMertens
