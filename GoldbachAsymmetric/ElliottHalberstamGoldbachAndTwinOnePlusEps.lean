import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux

/-!
Copyright (c) 2026 keqing (@muxkin). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Elliott–Halberstam Implies Goldbach `(1 + (1 + ε))` and Shifted Twin Primes `(1 - (1 + ε))`

End-to-end Lean 4.36.0 proof (zero custom axioms, zero unproved holes) that the official
community `StandardElliottHalberstam` hypothesis implies:

1. **Goldbach Proposition `(1 + (1 + ε))` with Sharp Dickman Asymptotic**:
   For every real `ε > 0` and `η > 0`, for all sufficiently large even integers `N`,
   the number of primes `p ∈ [2, N - 2]` such that `N - p` is either prime or `q₁ * q₂`
   with `q₁, q₂` prime and `q₁ ≤ q₂ ^ ε` is at least
   `(2 * dickmanRho (1 / ε) - η) * (2 * singularFactor N 1) * N / (log N) ^ 2`.

2. **Shifted Twin Prime Proposition `(1 - (1 + ε))` with Sharp Dickman Asymptotic**:
   For every real `ε > 0`, `η > 0`, and integer `h ≥ 1`, for all sufficiently large `X`,
   the number of primes `p ≤ X` such that `p + 2 * h` is either prime or `q₁ * q₂`
   with `q₁, q₂` prime and `q₁ ≤ q₂ ^ ε` is at least
   `(2 * dickmanRho (1 / ε) - η) * (2 * singularFactor (2 * h) 1) * X / (log X) ^ 2`.

This resolves both problems all the way to the Selberg parity-barrier limit `(1 ± (1 + ε))`
for every `ε > 0`, strictly improving the June 2026 conditional records `(1 + 1.4)` and
`(1 - 1.4)` of Li & Liu (`arXiv:2606.10599`).
-/

set_option autoImplicit false

namespace ElliottHalberstamOnePlusEps

open Finset Filter MeasureTheory intervalIntegral Set BuchstabSwitching ChenCore BjsBridge ChenMertens
open scoped BigOperators Topology

/-! ### Section 0: Official `StandardElliottHalberstam` Hypothesis -/

/-- Official Elliott–Halberstam conjecture statement matching `LinnikK3EhPairSieve.lean`. -/
def StandardElliottHalberstam : Prop :=
  ∀ θ A : ℝ, 0 < θ → θ < 1 → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ,
    (∀ d : ℕ, 1 ≤ d → Nat.Coprime (a d) d) →
    ∑ d ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊,
      |((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d = a d % d)).card : ℝ) -
        (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))| ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ A

/-! ### Section 1: Exact Dickman–Buchstab Duality and Parameter Selection -/

noncomputable def q_norm (s : ℝ) : ℝ := u_F s - u_f s

noncomputable def dickmanRho (u : ℝ) : ℝ := q_norm (u + 1)

theorem q_norm_continuousOn : ContinuousOn q_norm (Set.Ioi 0) :=
  u_F_continuousOn.sub u_f_continuousOn

theorem dickmanRho_continuousOn : ContinuousOn dickmanRho (Set.Ioi (-1)) := by
  refine q_norm_continuousOn.comp (continuousOn_id.add continuousOn_const) ?_
  intro u hu
  change -1 < u at hu
  change 0 < u + 1
  linarith

theorem q_norm_on_zero_two {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) : q_norm s = 1 := by
  unfold q_norm
  rw [u_F_on_zero_three hs0 (by linarith), u_f_le_two hs2, sub_zero]

theorem dickmanRho_on_neg_one_one {u : ℝ} (hu0 : -1 < u) (hu1 : u ≤ 1) : dickmanRho u = 1 :=
  q_norm_on_zero_two (by linarith) (by linarith)

private lemma continuousOn_div_shift_one {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0))
    {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t => g (t - 1) / (t - 1)) (Set.Icc a b) := by
  refine ContinuousOn.div (hg.comp (continuousOn_id.sub continuousOn_const) ?_)
    (continuousOn_id.sub continuousOn_const) ?_
  · intro t ht; change 0 < t - 1; linarith [ht.1]
  · intro t ht; change t - 1 ≠ 0; linarith [ht.1]

theorem q_norm_integral_eq {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    q_norm s - q_norm a = -∫ t in a..s, q_norm (t - 1) / (t - 1) := by
  have hF := u_F_integral_eq ha has
  have hf := u_f_integral_eq ha has
  have hintF : IntervalIntegrable (fun t => u_F (t - 1) / (t - 1)) volume a s :=
    (continuousOn_div_shift_one u_F_continuousOn (by linarith)).intervalIntegrable_of_Icc has
  have hintf : IntervalIntegrable (fun t => u_f (t - 1) / (t - 1)) volume a s :=
    (continuousOn_div_shift_one u_f_continuousOn (by linarith)).intervalIntegrable_of_Icc has
  have hsub : ∫ t in a..s, q_norm (t - 1) / (t - 1) =
      (∫ t in a..s, u_F (t - 1) / (t - 1)) - (∫ t in a..s, u_f (t - 1) / (t - 1)) := by
    rw [← intervalIntegral.integral_sub hintF hintf]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold q_norm
    ring
  rw [hsub]
  unfold q_norm
  linarith

theorem hasDerivAt_u_F {s : ℝ} (hs : 2 < s) :
    HasDerivAt u_F (u_f (s - 1) / (s - 1)) s := by
  have hc_on : ContinuousOn (fun t => u_f (t - 1) / (t - 1)) (Set.Ioi 1) := by
    refine ContinuousOn.div (u_f_continuousOn.comp (continuousOn_id.sub continuousOn_const) ?_)
      (continuousOn_id.sub continuousOn_const) ?_
    · intro t ht; change 1 < t at ht; change 0 < t - 1; linarith
    · intro t ht; change 1 < t at ht; change t - 1 ≠ 0; linarith
  have hcont : ContinuousAt (fun t => u_f (t - 1) / (t - 1)) s :=
    hc_on.continuousAt (Ioi_mem_nhds (by linarith))
  have hint : IntervalIntegrable (fun t => u_f (t - 1) / (t - 1)) volume 2 s :=
    (continuousOn_div_shift_one u_f_continuousOn (by norm_num)).intervalIntegrable_of_Icc hs.le
  have hprim : HasDerivAt (fun x => u_F 2 + ∫ t in (2 : ℝ)..x, u_f (t - 1) / (t - 1))
      (u_f (s - 1) / (s - 1)) s := by
    have hd := intervalIntegral.integral_hasDerivAt_right hint
      (hc_on.stronglyMeasurableAtFilter isOpen_Ioi s (by simp only [Set.mem_Ioi]; linarith))
      hcont
    simpa using hd.const_add (u_F 2)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  have h := u_F_integral_eq le_rfl (le_of_lt hx)
  linarith

theorem hasDerivAt_u_f {s : ℝ} (hs : 2 < s) :
    HasDerivAt u_f (u_F (s - 1) / (s - 1)) s := by
  have hc_on : ContinuousOn (fun t => u_F (t - 1) / (t - 1)) (Set.Ioi 1) := by
    refine ContinuousOn.div (u_F_continuousOn.comp (continuousOn_id.sub continuousOn_const) ?_)
      (continuousOn_id.sub continuousOn_const) ?_
    · intro t ht; change 1 < t at ht; change 0 < t - 1; linarith
    · intro t ht; change 1 < t at ht; change t - 1 ≠ 0; linarith
  have hcont : ContinuousAt (fun t => u_F (t - 1) / (t - 1)) s :=
    hc_on.continuousAt (Ioi_mem_nhds (by linarith))
  have hint : IntervalIntegrable (fun t => u_F (t - 1) / (t - 1)) volume 2 s :=
    (continuousOn_div_shift_one u_F_continuousOn (by norm_num)).intervalIntegrable_of_Icc hs.le
  have hprim : HasDerivAt (fun x => u_f 2 + ∫ t in (2 : ℝ)..x, u_F (t - 1) / (t - 1))
      (u_F (s - 1) / (s - 1)) s := by
    have hd := intervalIntegral.integral_hasDerivAt_right hint
      (hc_on.stronglyMeasurableAtFilter isOpen_Ioi s (by simp only [Set.mem_Ioi]; linarith))
      hcont
    simpa using hd.const_add (u_f 2)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  have h := u_f_integral_eq le_rfl (le_of_lt hx)
  linarith

theorem hasDerivAt_q_norm {s : ℝ} (hs : 2 < s) :
    HasDerivAt q_norm (-q_norm (s - 1) / (s - 1)) s := by
  have h := (hasDerivAt_u_F hs).sub (hasDerivAt_u_f hs)
  have hfun : u_F - u_f = q_norm := rfl
  rw [hfun] at h
  convert h using 1
  unfold q_norm
  ring

theorem q_norm_moving_window_eq {s : ℝ} (hs : 2 ≤ s) :
    (s - 1) * q_norm s = ∫ t in (s - 1)..s, q_norm t := by
  let W : ℝ → ℝ := fun x => (x - 1) * q_norm x - (∫ t in (1 : ℝ)..x, q_norm t) +
      (∫ t in (1 : ℝ)..(x - 1), q_norm t)
  have hsplit : ∀ x : ℝ, 2 ≤ x →
      (∫ t in (1 : ℝ)..x, q_norm t) - (∫ t in (1 : ℝ)..(x - 1), q_norm t) =
        ∫ t in (x - 1)..x, q_norm t := by
    intro x hx
    have hi1 : IntervalIntegrable q_norm volume 1 (x - 1) :=
      (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
        (by linarith)
    have hi2 : IntervalIntegrable q_norm volume (x - 1) x :=
      (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
        (by linarith)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  have hW2 : W 2 = 0 := by
    dsimp only [W]
    have hq2 : q_norm 2 = 1 := q_norm_on_zero_two (by norm_num) le_rfl
    have hint12 : ∫ t in (1 : ℝ)..2, q_norm t = 1 := by
      have hcongr : ∫ t in (1 : ℝ)..2, q_norm t = ∫ _ in (1 : ℝ)..2, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by norm_num)] at ht
        exact q_norm_on_zero_two (by linarith [ht.1]) ht.2
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hq2, hint12, h21, intervalIntegral.integral_same]
    ring
  rcases eq_or_lt_of_le hs with rfl | hlt
  · have hsp := hsplit 2 le_rfl
    dsimp only [W] at hW2
    linarith
  · have hW_cont : ContinuousOn W (Set.Icc 2 s) := by
      have hc1 : ContinuousOn (fun x : ℝ => (x - 1) * q_norm x) (Set.Icc 2 s) :=
        (continuousOn_id.sub continuousOn_const).mul
          (q_norm_continuousOn.mono fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1])
      have hi_big : IntervalIntegrable q_norm volume 1 s :=
        (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
          (by linarith)
      have hc2 : ContinuousOn (fun x => ∫ t in (1 : ℝ)..x, q_norm t) (Set.Icc 2 s) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval' hi_big left_mem_uIcc
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ s)] at hprim
        exact hprim.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
      have hc3 : ContinuousOn (fun x => ∫ t in (1 : ℝ)..(x - 1), q_norm t) (Set.Icc 2 s) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval' hi_big left_mem_uIcc
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ s)] at hprim
        exact hprim.comp (continuousOn_id.sub continuousOn_const) fun x hx => by
          change 1 ≤ x - 1 ∧ x - 1 ≤ s
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hc1.sub hc2).add hc3
    have hW_deriv : ∀ x ∈ Set.Ioo 2 s, HasDerivAt W 0 x := by
      intro x hx
      have hx2 : 2 < x := hx.1
      have hlin : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
      have hd1 : HasDerivAt (fun y : ℝ => (y - 1) * q_norm y)
          (1 * q_norm x + (x - 1) * (-q_norm (x - 1) / (x - 1))) x :=
        hlin.mul (hasDerivAt_q_norm hx2)
      have hmeas : StronglyMeasurableAtFilter q_norm (𝓝 x) volume :=
        q_norm_continuousOn.stronglyMeasurableAtFilter isOpen_Ioi x (by simp only [Set.mem_Ioi]; linarith)
      have hmeas1 : StronglyMeasurableAtFilter q_norm (𝓝 (x - 1)) volume :=
        q_norm_continuousOn.stronglyMeasurableAtFilter isOpen_Ioi (x - 1) (by simp only [Set.mem_Ioi]; linarith)
      have hi_x : IntervalIntegrable q_norm volume 1 x :=
        (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
          (by linarith)
      have hi_x1 : IntervalIntegrable q_norm volume 1 (x - 1) :=
        (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
          (by linarith)
      have hd2 : HasDerivAt (fun y => ∫ t in (1 : ℝ)..y, q_norm t) (q_norm x) x :=
        intervalIntegral.integral_hasDerivAt_right hi_x hmeas
          (q_norm_continuousOn.continuousAt (Ioi_mem_nhds (by linarith)))
      have hd3_inner : HasDerivAt (fun z => ∫ t in (1 : ℝ)..z, q_norm t) (q_norm (x - 1)) (x - 1) :=
        intervalIntegral.integral_hasDerivAt_right hi_x1 hmeas1
          (q_norm_continuousOn.continuousAt (Ioi_mem_nhds (by linarith)))
      have hd3 : HasDerivAt (fun y => ∫ t in (1 : ℝ)..(y - 1), q_norm t) (q_norm (x - 1) * 1) x := by
        simpa [Function.comp_def] using hd3_inner.comp x hlin
      have hd_tot : HasDerivAt W
          (1 * q_norm x + (x - 1) * (-q_norm (x - 1) / (x - 1)) - q_norm x + q_norm (x - 1) * 1) x :=
        (hd1.sub hd2).add hd3
      have hzero : 1 * q_norm x + (x - 1) * (-q_norm (x - 1) / (x - 1)) - q_norm x + q_norm (x - 1) * 1 = 0 := by
        have hne : x - 1 ≠ 0 := by linarith
        field_simp [hne]
        ring
      rwa [hzero] at hd_tot
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hW_cont hW_deriv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero, hW2, sub_zero] at hftc
    have hsp := hsplit s hs
    have hWs : W s = (s - 1) * q_norm s - (∫ t in (1 : ℝ)..s, q_norm t) +
        (∫ t in (1 : ℝ)..(s - 1), q_norm t) := rfl
    rw [hWs] at hftc
    linarith

private theorem q_norm_pos_on_Icc_nat :
    ∀ n : ℕ, ∀ s ∈ Set.Icc (1 : ℝ) ((n : ℝ) + 2), 0 < q_norm s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [q_norm_on_zero_two (by linarith [hs.1]) (by norm_num at hs; exact hs.2)]
    exact zero_lt_one
  | succ n ih =>
    intro s hs
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hle : s ≤ (n : ℝ) + 2
    · exact ih s ⟨hs.1, hle⟩
    · push Not at hle
      set B : Set ℝ := Set.Icc ((n : ℝ) + 2) (((n + 1 : ℕ) : ℝ) + 2) ∩ q_norm ⁻¹' Set.Iic 0
      by_contra hnotpos
      push Not at hnotpos
      have hB_ne : B.Nonempty := ⟨s, ⟨hle.le, hs.2⟩, hnotpos⟩
      have hB_bdd : BddBelow B := ⟨(n : ℝ) + 2, fun x hx => hx.1.1⟩
      have hB_closed : IsClosed B := by
        have hsub : Set.Icc ((n : ℝ) + 2) (((n + 1 : ℕ) : ℝ) + 2) ⊆ Set.Ioi 0 := fun x hx => by
          simp only [Set.mem_Ioi]; linarith [hx.1]
        exact (q_norm_continuousOn.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hs0_mem : sInf B ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
      set s₀ := sInf B
      have hs₀_ge : (n : ℝ) + 2 ≤ s₀ := hs0_mem.1.1
      have hs₀_gt : (n : ℝ) + 2 < s₀ := by
        rcases eq_or_lt_of_le hs₀_ge with heq | hgt
        · have hpos_left := ih ((n : ℝ) + 2) ⟨by linarith, le_rfl⟩
          rw [heq] at hpos_left
          have hle0 : q_norm s₀ ≤ 0 := hs0_mem.2
          linarith
        · exact hgt
      have hs₀_gt2 : 2 < s₀ := by linarith
      have hq_s0 : q_norm s₀ ≤ 0 := hs0_mem.2
      have hpos_left_win : ∀ t ∈ Set.Ico (s₀ - 1) s₀, 0 < q_norm t := by
        intro t ht
        rcases le_or_gt t ((n : ℝ) + 2) with ht_le | ht_gt
        · exact ih t ⟨by linarith [ht.1], ht_le⟩
        · by_contra hle0
          push Not at hle0
          have htB : t ∈ B := ⟨⟨ht_gt.le, by linarith [ht.2, hs0_mem.1.2]⟩, hle0⟩
          have hcs := csInf_le hB_bdd htB
          linarith [ht.2]
      have hpos_end : 0 < q_norm (s₀ - 1) := hpos_left_win (s₀ - 1) ⟨le_rfl, by linarith⟩
      have hcont_end : ContinuousAt q_norm (s₀ - 1) :=
        q_norm_continuousOn.continuousAt (Ioi_mem_nhds (by linarith))
      rw [Metric.continuousAt_iff] at hcont_end
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont_end (q_norm (s₀ - 1) / 2) (by linarith)
      set η := min (δ / 2) (1 / 2)
      have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
      have hη_le1 : η ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
      have hi1 : IntervalIntegrable q_norm volume (s₀ - 1) (s₀ - 1 + η) :=
        (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
          (by linarith)
      have hi2 : IntervalIntegrable q_norm volume (s₀ - 1 + η) s₀ :=
        (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
          (by linarith)
      have hsplit_int := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hint1_pos : η * (q_norm (s₀ - 1) / 2) ≤ ∫ t in (s₀ - 1)..(s₀ - 1 + η), q_norm t := by
        have hle_on : ∀ t ∈ Set.Icc (s₀ - 1) (s₀ - 1 + η), q_norm (s₀ - 1) / 2 ≤ q_norm t := by
          intro t ht
          have hdist : dist t (s₀ - 1) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
            have : η ≤ δ / 2 := min_le_left _ _
            linarith [ht.2]
          have hd := hδ hdist
          rw [Real.dist_eq, abs_lt] at hd
          linarith [hd.1]
        have hmono := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi1 hle_on
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith
      have hint2_nn : 0 ≤ ∫ t in (s₀ - 1 + η)..s₀, q_norm t := by
        refine intervalIntegral.integral_nonneg (by linarith) fun t ht => ?_
        rcases eq_or_lt_of_le ht.2 with rfl | hlt_s0
        · by_contra hneg
          push Not at hneg
          have hc0 : ContinuousAt q_norm s₀ :=
            q_norm_continuousOn.continuousAt (Ioi_mem_nhds (by linarith))
          rw [Metric.continuousAt_iff] at hc0
          obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hc0 (-q_norm s₀ / 2) (by linarith)
          set t₁ := max (s₀ - 1) (s₀ - δ₀ / 2)
          have ht₁_lt : t₁ < s₀ := max_lt (by linarith) (by linarith)
          have ht₁_ge : s₀ - 1 ≤ t₁ := le_max_left _ _
          have hpt := hpos_left_win t₁ ⟨ht₁_ge, ht₁_lt⟩
          have hd0 : dist t₁ s₀ < δ₀ := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            have : s₀ - δ₀ / 2 ≤ t₁ := le_max_right _ _
            linarith
          have hclose := hδ₀ hd0
          rw [Real.dist_eq, abs_lt] at hclose
          linarith [hclose.2]
        · exact (hpos_left_win t ⟨by linarith [ht.1], hlt_s0⟩).le
      have hmw := q_norm_moving_window_eq hs₀_gt2.le
      have hlhs_le : (s₀ - 1) * q_norm s₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hq_s0
      have hrhs_pos : 0 < ∫ t in (s₀ - 1)..s₀, q_norm t := by
        have : 0 < η * (q_norm (s₀ - 1) / 2) := mul_pos hη_pos (by linarith)
        linarith
      linarith

theorem q_norm_pos {s : ℝ} (hs : 0 < s) : 0 < q_norm s := by
  rcases le_or_gt s 2 with hs2 | hs2
  · rw [q_norm_on_zero_two hs hs2]; exact zero_lt_one
  · exact q_norm_pos_on_Icc_nat (Nat.ceil s) s ⟨by linarith, by linarith [Nat.le_ceil s]⟩

theorem dickmanRho_pos {u : ℝ} (hu : -1 < u) : 0 < dickmanRho u :=
  q_norm_pos (by linarith)

theorem q_norm_strictAntiOn : StrictAntiOn q_norm (Set.Ici 2) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have h := q_norm_integral_eq ha hab.le
  have hint_cont : ContinuousOn (fun t => q_norm (t - 1) / (t - 1)) (Set.Icc a b) :=
    continuousOn_div_shift_one q_norm_continuousOn (by linarith)
  have hmin_pos : ∃ c₀ > 0, ∀ t ∈ Set.Icc a b, c₀ ≤ q_norm (t - 1) / (t - 1) := by
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hint_cont
    refine ⟨q_norm (t₀ - 1) / (t₀ - 1), ?_, fun t ht => ht₀_min ht⟩
    exact div_pos (q_norm_pos (by linarith [ht₀_mem.1])) (by linarith [ht₀_mem.1])
  rcases hmin_pos with ⟨c₀, hc₀_pos, hc₀_le⟩
  have hint_ge : (b - a) * c₀ ≤ ∫ t in a..b, q_norm (t - 1) / (t - 1) := by
    have hi_ab : IntervalIntegrable (fun t => q_norm (t - 1) / (t - 1)) volume a b :=
      hint_cont.intervalIntegrable_of_Icc hab.le
    have hm := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hi_ab hc₀_le
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hpos : 0 < ∫ t in a..b, q_norm (t - 1) / (t - 1) :=
    lt_of_lt_of_le (mul_pos (by linarith) hc₀_pos) hint_ge
  linarith

theorem dickmanRho_strictAntiOn : StrictAntiOn dickmanRho (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  exact q_norm_strictAntiOn (show (2 : ℝ) ≤ a + 1 by linarith)
    (show (2 : ℝ) ≤ b + 1 by linarith) (by linarith)

theorem q_norm_antitoneOn : AntitoneOn q_norm (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  rcases le_or_gt b 2 with hb2 | hb2
  · rw [q_norm_on_zero_two ha (hab.trans hb2), q_norm_on_zero_two hb hb2]
  · rcases le_or_gt a 2 with ha2 | ha2
    · rw [q_norm_on_zero_two ha ha2]
      have hlt := q_norm_strictAntiOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb2.le) hb2
      rw [q_norm_on_zero_two (by norm_num) le_rfl] at hlt
      exact hlt.le
    · exact q_norm_strictAntiOn.antitoneOn (Set.mem_Ici.mpr ha2.le) (Set.mem_Ici.mpr hb2.le) hab

theorem q_norm_le_one {s : ℝ} (hs : 0 < s) : q_norm s ≤ 1 := by
  rcases le_or_gt s 2 with hs2 | hs2
  · rw [q_norm_on_zero_two hs hs2]
  · have h := q_norm_antitoneOn (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) (Set.mem_Ioi.mpr hs) hs2.le
    rwa [q_norm_on_zero_two (by norm_num) le_rfl] at h

theorem dickmanRho_le_inv {u : ℝ} (hu : 1 ≤ u) : dickmanRho u ≤ 1 / u := by
  unfold dickmanRho
  have hs : (2 : ℝ) ≤ u + 1 := by linarith
  have hmw := q_norm_moving_window_eq hs
  have hi : IntervalIntegrable q_norm volume (u + 1 - 1) (u + 1) :=
    (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
      (by linarith)
  have hint_le : ∫ t in (u + 1 - 1)..(u + 1), q_norm t ≤ 1 := by
    have hm := intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
      fun t ht => q_norm_le_one (by linarith [ht.1])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  rw [le_div_iff₀ (by linarith), mul_comm]
  linarith

theorem dickmanRho_tendsto_zero : Tendsto dickmanRho atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (2 / ε), fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have huε : 2 / ε ≤ u := (le_max_right _ _).trans hu
  have hpos : 0 < dickmanRho u := dickmanRho_pos (by linarith)
  have hle : dickmanRho u ≤ 1 / u := dickmanRho_le_inv hu1
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  have hinv : 1 / u ≤ ε / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
    nlinarith
  linarith

theorem integral_u_F_div_sub_eq {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : 2 * b ≤ c) :
    ∫ x in a..b, u_F ((c - x) / x) / (x * (c - x)) = (u_f (c / a) - u_f (c / b)) / c := by
  have hc_pos : 0 < c := by linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let Φ : ℝ → ℝ := fun x => -(u_f (c / x) / c)
    have hΦ_cont : ContinuousOn Φ (Set.Icc a b) := by
      refine ContinuousOn.neg (ContinuousOn.div_const ?_ c)
      refine u_f_continuousOn.comp (continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_
      intro x hx; change 0 < c / x; exact div_pos hc_pos (by linarith [hx.1])
    have hΦ_deriv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt Φ (u_F ((c - x) / x) / (x * (c - x))) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ha hx.1
      have hcx_gt2 : 2 < c / x := by rw [lt_div_iff₀ hx_pos]; linarith [hx.2]
      have hd_div : HasDerivAt (fun y => c / y) (-c / x ^ 2) x := by
        simpa [div_eq_mul_inv, sq] using (hasDerivAt_inv hx_pos.ne').const_mul c
      have hd_uf : HasDerivAt (fun y => u_f (c / y))
          ((u_F (c / x - 1) / (c / x - 1)) * (-c / x ^ 2)) x :=
        (hasDerivAt_u_f hcx_gt2).comp x hd_div
      have hd_Φ : HasDerivAt Φ (-(((u_F (c / x - 1) / (c / x - 1)) * (-c / x ^ 2)) / c)) x :=
        (hd_uf.div_const c).neg
      convert hd_Φ using 1
      have hsub : c / x - 1 = (c - x) / x := by field_simp [hx_pos.ne']
      rw [hsub]
      have hcx_ne : c - x ≠ 0 := by linarith [hx.2]
      field_simp [hx_pos.ne', hc_pos.ne', hcx_ne]
    have hcont_int : ContinuousOn (fun x => u_F ((c - x) / x) / (x * (c - x))) (Set.Icc a b) := by
      refine ContinuousOn.div ?_ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
      · refine u_F_continuousOn.comp
          ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_
        intro x hx; change 0 < (c - x) / x
        exact div_pos (by linarith [hx.2]) (by linarith [hx.1])
      · intro x hx; change x * (c - x) ≠ 0
        exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΦ_cont hΦ_deriv
      (hcont_int.intervalIntegrable_of_Icc hab)
    rw [hftc]; dsimp only [Φ]; ring

theorem integral_u_f_div_sub_eq {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : 2 * b ≤ c) :
    ∫ x in a..b, u_f ((c - x) / x) / (x * (c - x)) = (u_F (c / a) - u_F (c / b)) / c := by
  have hc_pos : 0 < c := by linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let Φ : ℝ → ℝ := fun x => -(u_F (c / x) / c)
    have hΦ_cont : ContinuousOn Φ (Set.Icc a b) := by
      refine ContinuousOn.neg (ContinuousOn.div_const ?_ c)
      refine u_F_continuousOn.comp (continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_
      intro x hx; change 0 < c / x; exact div_pos hc_pos (by linarith [hx.1])
    have hΦ_deriv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt Φ (u_f ((c - x) / x) / (x * (c - x))) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ha hx.1
      have hcx_gt2 : 2 < c / x := by rw [lt_div_iff₀ hx_pos]; linarith [hx.2]
      have hd_div : HasDerivAt (fun y => c / y) (-c / x ^ 2) x := by
        simpa [div_eq_mul_inv, sq] using (hasDerivAt_inv hx_pos.ne').const_mul c
      have hd_uF : HasDerivAt (fun y => u_F (c / y))
          ((u_f (c / x - 1) / (c / x - 1)) * (-c / x ^ 2)) x :=
        (hasDerivAt_u_F hcx_gt2).comp x hd_div
      have hd_Φ : HasDerivAt Φ (-(((u_f (c / x - 1) / (c / x - 1)) * (-c / x ^ 2)) / c)) x :=
        (hd_uF.div_const c).neg
      convert hd_Φ using 1
      have hsub : c / x - 1 = (c - x) / x := by field_simp [hx_pos.ne']
      rw [hsub]
      have hcx_ne : c - x ≠ 0 := by linarith [hx.2]
      field_simp [hx_pos.ne', hc_pos.ne', hcx_ne]
    have hcont_int : ContinuousOn (fun x => u_f ((c - x) / x) / (x * (c - x))) (Set.Icc a b) := by
      refine ContinuousOn.div ?_ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
      · refine u_f_continuousOn.comp
          ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_
        intro x hx; change 0 < (c - x) / x
        exact div_pos (by linarith [hx.2]) (by linarith [hx.1])
      · intro x hx; change x * (c - x) ≠ 0
        exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΦ_cont hΦ_deriv
      (hcont_int.intervalIntegrable_of_Icc hab)
    rw [hftc]; dsimp only [Φ]; ring

theorem exact_dickman_buchstab_general_cancellation {α β : ℝ}
    (hα : 0 < α) (hβ : β ≤ 1 / 2) (hαβ : α < min β (1 / 3)) :
    let β₃ := min β (1 / 3)
    u_f (1 / α) -
      (∫ u₁ in β..(1 / 2 : ℝ), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁))) -
      (∫ u₁ in α..β₃,
        (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) =
    dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) := by
  intro β₃
  have hβ_pos : 0 < β := lt_of_lt_of_le hα (hαβ.le.trans (min_le_left _ _))
  have hβ₃_pos : 0 < β₃ := lt_trans hα hαβ
  have hβ₃_le : β₃ ≤ 1 / 3 := min_le_right _ _
  have hT2 : ∫ u₁ in β..(1 / 2 : ℝ), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁)) = u_f (1 / β) := by
    have h := integral_u_F_div_sub_eq hβ_pos hβ (by norm_num : 2 * (1 / 2 : ℝ) ≤ 1)
    have hf2 : u_f (1 / (1 / 2 : ℝ)) = 0 := u_f_le_two (by norm_num)
    rw [h, hf2, sub_zero, div_one]
  have hT3_inner : EqOn
      (fun u₁ => (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2),
        u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)))
      (fun u₁ => u_f ((1 - u₁) / u₁) / (u₁ * (1 - u₁)))
      (Set.uIcc α β₃) := by
    intro u₁ hu₁
    dsimp only
    rw [Set.uIcc_of_le hαβ.le] at hu₁
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hα hu₁.1
    have hu₁_le : u₁ ≤ (1 - u₁) / 2 := by linarith [hu₁.2]
    have h1u_pos : 1 - u₁ ≠ 0 := by linarith [hu₁.2]
    have hinner := integral_u_F_div_sub_eq hu₁_pos hu₁_le (by linarith : 2 * ((1 - u₁) / 2) ≤ 1 - u₁)
    have htwo : (1 - u₁) / ((1 - u₁) / 2) = 2 := by field_simp [h1u_pos]
    rw [hinner, htwo, u_f_le_two le_rfl, sub_zero]
    field_simp [hu₁_pos.ne', h1u_pos]
  have hT3 : ∫ u₁ in α..β₃,
      (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) =
      u_F (1 / α) - u_F (1 / β₃) := by
    rw [intervalIntegral.integral_congr hT3_inner]
    have h := integral_u_f_div_sub_eq hα hαβ.le (by linarith : 2 * β₃ ≤ 1)
    rw [h, div_one]
  have huF_eq : u_F (1 / β₃) = u_F (1 / β) := by
    rcases le_or_gt β (1 / 3) with hle | hgt
    · rw [show β₃ = β from min_eq_left hle]
    · rw [show β₃ = 1 / 3 from min_eq_right hgt.le,
        u_F_on_zero_three (by norm_num) (by norm_num),
        u_F_on_zero_three (one_div_pos.mpr hβ_pos) ((div_le_iff₀ hβ_pos).mpr (by linarith))]
  rw [hT2, hT3, huF_eq]
  unfold dickmanRho q_norm
  have h1 : 1 / β - 1 + 1 = 1 / β := by ring
  have h2 : 1 / α - 1 + 1 = 1 / α := by ring
  rw [h1, h2]; ring

/-- Chooses `(δ_m, α, β)` for any `ε > 0, η_ρ > 0` achieving `dickmanRho (1 / ε) - η_ρ`
with `(q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε` whenever `q₁ * q₂ ≥ X ^ (1 - δ_m)` and `q₁ < X ^ β`. -/
theorem exists_sieve_exponents_for_eps {ε η_ρ : ℝ} (hε : 0 < ε) (hη : 0 < η_ρ) :
    ∃ δ_m α β : ℝ,
      0 < δ_m ∧ δ_m ≤ 1 / 4 ∧
      0 < α ∧ 0 < β ∧ β ≤ 1 / 2 ∧ α < min β (1 / 3) ∧
      (∀ (X q₁ q₂ : ℕ), 2 ≤ X → 1 ≤ q₁ → q₁ ≤ q₂ →
        (X : ℝ) ^ (1 - δ_m) ≤ ((q₁ * q₂ : ℕ) : ℝ) → (q₁ : ℝ) < (X : ℝ) ^ β →
        (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε) ∧
      max (dickmanRho (1 / ε) - η_ρ) (dickmanRho (1 / β - 1) / 2) ≤
        dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) := by
  have hβ_choice : ∃ δ_m β : ℝ,
      0 < δ_m ∧ δ_m ≤ 1 / 4 ∧ 0 < β ∧ β ≤ 1 / 2 ∧
      (∀ (X q₁ q₂ : ℕ), 2 ≤ X → 1 ≤ q₁ → q₁ ≤ q₂ →
        (X : ℝ) ^ (1 - δ_m) ≤ ((q₁ * q₂ : ℕ) : ℝ) → (q₁ : ℝ) < (X : ℝ) ^ β →
        (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε) ∧
      dickmanRho (1 / ε) - η_ρ / 2 ≤ dickmanRho (1 / β - 1) := by
    rcases le_or_gt 1 ε with hε1 | hε1
    · refine ⟨1 / 4, 1 / 2, by norm_num, le_rfl, by norm_num, le_rfl, ?_, ?_⟩
      · intro X q₁ q₂ _ hq₁ hq₁₂ _ _
        have hq₂1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₁.trans hq₁₂
        calc (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₁₂
          _ = (q₂ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (q₂ : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hq₂1 hε1
      · have h1 : dickmanRho (1 / ε) = 1 :=
          dickmanRho_on_neg_one_one (by linarith [one_div_pos.mpr hε]) ((div_le_one hε).mpr hε1)
        have h2 : dickmanRho (1 / (1 / 2 : ℝ) - 1) = 1 := by
          norm_num; exact dickmanRho_on_neg_one_one (by norm_num) le_rfl
        linarith
    · have hcont : ContinuousAt dickmanRho (1 / ε) :=
        dickmanRho_continuousOn.continuousAt (Ioi_mem_nhds (by linarith [one_div_pos.mpr hε]))
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨δ_c, hδc_pos, hδc⟩ := hcont (η_ρ / 2) (half_pos hη)
      set δ_m : ℝ := min (1 / 4) ((ε * δ_c / 2) / (1 + ε + ε * δ_c / 2))
      have hδm_pos : 0 < δ_m := by dsimp [δ_m]; positivity
      have hδm_14 : δ_m ≤ 1 / 4 := min_le_left _ _
      have h1m_pos : 0 < 1 - δ_m := by linarith
      set β : ℝ := ε * (1 - δ_m) / (1 + ε)
      have hβ_pos : 0 < β := by dsimp [β]; positivity
      have hβ_half : β ≤ 1 / 2 := by
        dsimp [β]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      refine ⟨δ_m, β, hδm_pos, hδm_14, hβ_pos, hβ_half, ?_, ?_⟩
      · intro X q₁ q₂ hX2 hq₁ _ hprod hq₁_lt
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
        have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
        have hq₂_gt : (X : ℝ) ^ (1 - δ_m - β) < (q₂ : ℝ) := by
          have h1 : (X : ℝ) ^ (1 - δ_m) = (X : ℝ) ^ β * (X : ℝ) ^ (1 - δ_m - β) := by
            rw [← Real.rpow_add hX_pos]; congr 2; ring
          have hmul : (q₁ : ℝ) * (X : ℝ) ^ (1 - δ_m - β) < (q₁ : ℝ) * (q₂ : ℝ) := by
            calc (q₁ : ℝ) * (X : ℝ) ^ (1 - δ_m - β)
                < (X : ℝ) ^ β * (X : ℝ) ^ (1 - δ_m - β) :=
                  mul_lt_mul_of_pos_right hq₁_lt (Real.rpow_pos_of_pos hX_pos _)
              _ = (X : ℝ) ^ (1 - δ_m) := h1.symm
              _ ≤ ((q₁ * q₂ : ℕ) : ℝ) := hprod
              _ = (q₁ : ℝ) * (q₂ : ℝ) := Nat.cast_mul q₁ q₂
          exact lt_of_mul_lt_mul_left hmul hq₁_pos.le
        have hexp_eq : (1 - δ_m - β) * ε = β := by
          dsimp [β]; field_simp [(by linarith : 1 + ε ≠ 0)]; ring
        calc (q₁ : ℝ) ≤ (X : ℝ) ^ β := hq₁_lt.le
          _ = ((X : ℝ) ^ (1 - δ_m - β)) ^ ε := by
              rw [← Real.rpow_mul hX_pos.le, hexp_eq]
          _ ≤ (q₂ : ℝ) ^ ε :=
              Real.rpow_le_rpow (Real.rpow_nonneg hX_pos.le _) hq₂_gt.le hε.le
      · have hdiff_eq : (1 / β - 1) - 1 / ε = (1 + ε) * δ_m / (ε * (1 - δ_m)) := by
          dsimp [β]
          field_simp [hε.ne', h1m_pos.ne', (by linarith : 1 + ε ≠ 0)]
          ring
        have hdiff_nn : 0 ≤ (1 / β - 1) - 1 / ε := by rw [hdiff_eq]; positivity
        have hδm_bd : δ_m ≤ (ε * δ_c / 2) / (1 + ε + ε * δ_c / 2) := min_le_right _ _
        have hdiff_lt : (1 / β - 1) - 1 / ε < δ_c := by
          rw [hdiff_eq, div_lt_iff₀ (mul_pos hε h1m_pos)]
          have hmul := (le_div_iff₀ (by positivity : 0 < 1 + ε + ε * δ_c / 2)).mp hδm_bd
          have hkey : (1 + ε) * δ_m ≤ (ε * δ_c / 2) * (1 - δ_m) := by nlinarith
          have hpos2 : 0 < ε * (1 - δ_m) * δ_c := by positivity
          nlinarith
        have hdist : dist (1 / β - 1) (1 / ε) < δ_c := by
          rw [Real.dist_eq, abs_of_nonneg hdiff_nn]; exact hdiff_lt
        have hc := hδc hdist
        rw [Real.dist_eq, abs_lt] at hc
        linarith [hc.1]
  rcases hβ_choice with ⟨δ_m, β, hδm_pos, hδm_14, hβ_pos, hβ_half, hexp_suff, hρ_lo⟩
  set β₃ := min β (1 / 3)
  have hβ₃_pos : 0 < β₃ := lt_min hβ_pos (by norm_num)
  have hρβ_pos : 0 < dickmanRho (1 / β - 1) := by
    have : (2 : ℝ) ≤ 1 / β := (le_div_iff₀ hβ_pos).mpr (by linarith)
    exact dickmanRho_pos (by linarith)
  set τ := min (η_ρ / 2) (dickmanRho (1 / β - 1) / 2)
  have hτ_pos : 0 < τ := lt_min (half_pos hη) (half_pos hρβ_pos)
  have htend := Metric.tendsto_atTop.mp dickmanRho_tendsto_zero τ hτ_pos
  rcases htend with ⟨U₀, hU₀⟩
  set U₁ := max 2 (max U₀ (2 / β₃))
  have hU₁_pos : 0 < U₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set α := 1 / (U₁ + 1)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < β₃ := by
    dsimp [α]
    rw [div_lt_iff₀ (by linarith)]
    have : 2 / β₃ ≤ U₁ := (le_max_right _ _).trans (le_max_right _ _)
    have hmul : 2 ≤ U₁ * β₃ := (div_le_iff₀ hβ₃_pos).mp this
    linarith
  have h1α_eq : 1 / α - 1 = U₁ := by dsimp [α]; field_simp [(by linarith : U₁ + 1 ≠ 0)]; ring
  have hρα_lt : dickmanRho (1 / α - 1) < τ := by
    have h := hU₀ (1 / α - 1) (by rw [h1α_eq]; exact (le_max_left _ _).trans (le_max_right _ _))
    have hpos : 0 < dickmanRho (1 / α - 1) := by rw [h1α_eq]; exact dickmanRho_pos (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at h
    exact h
  refine ⟨δ_m, α, β, hδm_pos, hδm_14, hα_pos, hβ_pos, hβ_half, hα_lt, hexp_suff, ?_⟩
  rw [max_le_iff]
  have hτ1 : τ ≤ η_ρ / 2 := min_le_left _ _
  have hτ2 : τ ≤ dickmanRho (1 / β - 1) / 2 := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

/-! ### Section 2: Piecewise-Constant Sifting-Level Riemann-Sum Upper Approximation -/

private lemma u_F_min_cutoff_eq {rem c z : ℝ}
    (hc_pos : 0 < c) (hz_le_c : z ≤ c) (hz_pos : 0 < z) (hrem_pos : 0 < rem)
    (hwhen_lt : z < c → rem ≤ 3 * z) :
    u_F (rem / z) = u_F (rem / c) := by
  rcases eq_or_lt_of_le hz_le_c with rfl | hlt
  · rfl
  · have h3z : rem / z ≤ 3 := (div_le_iff₀ hz_pos).mpr (by linarith [hwhen_lt hlt])
    have h3c : rem / c ≤ 3 :=
      (div_le_div_of_nonneg_left hrem_pos.le hz_pos hz_le_c).trans h3z
    rw [u_F_on_zero_three (div_pos hrem_pos hz_pos) h3z,
      u_F_on_zero_three (div_pos hrem_pos hc_pos) h3c]

private lemma intervalIntegral_sum_uniform_grid {a b : ℝ} {g : ℝ → ℝ} (M : ℕ)
    (hab : a ≤ b) (hM : 1 ≤ M)
    (hg : ContinuousOn g (Set.Icc a b)) :
    let h := (b - a) / (M : ℝ)
    ∫ x in a..b, g x =
      ∑ j ∈ Finset.range M, ∫ x in (a + (j : ℝ) * h)..(a + ((j + 1 : ℕ) : ℝ) * h), g x := by
  intro h
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hM_pos.le
  let t : ℕ → ℝ := fun j => a + (j : ℝ) * h
  have ht0 : t 0 = a := by simp [t]
  have htM : t M = b := by dsimp [t, h]; field_simp [hM_pos.ne']; ring
  have haux : ∀ k ≤ M,
      IntervalIntegrable g volume (t 0) (t k) ∧
        ∫ x in (t 0)..(t k), g x = ∑ j ∈ Finset.range k, ∫ x in (t j)..(t (j + 1)), g x := by
    intro k hk
    induction k with
    | zero => exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ r ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨hi_r, heq_r⟩
      have htr : t r ≤ t (r + 1) := by dsimp [t]; push_cast; linarith
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
      have hsub : Set.Icc (t r) (t (r + 1)) ⊆ Set.Icc a b := fun x hx =>
        ⟨by dsimp [t] at hx; nlinarith [hx.1], by rw [← htM]; dsimp [t] at hx ⊢; nlinarith [hx.2]⟩
      have hstep : IntervalIntegrable g volume (t r) (t (r + 1)) :=
        (hg.mono hsub).intervalIntegrable_of_Icc htr
      exact ⟨hi_r.trans hstep, by
        rw [Finset.sum_range_succ, ← heq_r, intervalIntegral.integral_add_adjacent_intervals hi_r hstep]⟩
  have hres := (haux M le_rfl).2
  rwa [ht0, htM] at hres

noncomputable def gridT2 (β : ℝ) (M j : ℕ) : ℝ :=
  β + (j : ℝ) * ((1 / 2 - β) / (M : ℝ))

noncomputable def gridZ2 (β δ : ℝ) (M j : ℕ) : ℝ :=
  min (gridT2 β M j) (1 - 2 * δ - gridT2 β M (j + 1))

noncomputable def gridA3 (α β₃ : ℝ) (M i : ℕ) : ℝ :=
  α + (i : ℝ) * ((β₃ - α) / (M : ℝ))

noncomputable def gridB3 (α β₃ : ℝ) (M i : ℕ) : ℝ :=
  gridA3 α β₃ M (i + 1)

noncomputable def gridC3 (α β₃ : ℝ) (M i j : ℕ) : ℝ :=
  gridA3 α β₃ M i + (j : ℝ) * (((1 - gridA3 α β₃ M i) / 2 - gridA3 α β₃ M i) / (M : ℝ))

noncomputable def gridD3 (α β₃ : ℝ) (M i j : ℕ) : ℝ :=
  gridC3 α β₃ M i (j + 1)

noncomputable def gridZ3 (α β₃ δ : ℝ) (M i j : ℕ) : ℝ :=
  min (gridC3 α β₃ M i j) (1 - 2 * δ - gridB3 α β₃ M i - gridD3 α β₃ M i j)

theorem exists_bin_index_of_mem_Ico {a b x : ℝ} {M : ℕ} (hM : 1 ≤ M) (hlo : a ≤ x) (hhi : x < b) :
    ∃ j < M,
      a + (j : ℝ) * ((b - a) / (M : ℝ)) ≤ x ∧
      x < a + ((j + 1 : ℕ) : ℝ) * ((b - a) / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hab : 0 < b - a := by linarith
  set h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos hab hM_pos
  set j : ℕ := Nat.floor ((x - a) / h)
  have hx_nn : 0 ≤ (x - a) / h := div_nonneg (by linarith) hh_pos.le
  have hj_lt : j < M := by
    rw [Nat.floor_lt hx_nn, div_lt_iff₀ hh_pos]
    have : (M : ℝ) * h = b - a := by dsimp [h]; field_simp [hM_pos.ne']
    linarith
  refine ⟨j, hj_lt, ?_, ?_⟩
  · have h1 : (j : ℝ) ≤ (x - a) / h := Nat.floor_le hx_nn
    have h2 := (le_div_iff₀ hh_pos).mp h1
    linarith
  · have h1 : (x - a) / h < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := (div_lt_iff₀ hh_pos).mp h1
    push_cast
    linarith

private lemma grid_props_T2 {β δ : ℝ} {M : ℕ}
    (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2) (hδ_64 : δ ≤ 1 / 64) (hM1 : 1 ≤ M) :
    ∀ j < M,
      0 < gridT2 β M j ∧ gridT2 β M j < gridT2 β M (j + 1) ∧
      β ≤ gridT2 β M j ∧ gridT2 β M (j + 1) ≤ 1 / 2 ∧
      min β (7 / 16) ≤ gridZ2 β δ M j ∧ gridZ2 β δ M j ≤ gridT2 β M j ∧
      gridZ2 β δ M j + δ ≤ (1 - δ) - gridT2 β M (j + 1) := by
  intro j hj
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hh₂_pos : 0 < (1 / 2 - β) / (M : ℝ) := div_pos (by linarith) hM_pos
  have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
  have ht_ge : β ≤ gridT2 β M j := by unfold gridT2; exact le_add_of_nonneg_right (by positivity)
  have ht1_le : gridT2 β M (j + 1) ≤ 1 / 2 := by
    have hM_eq : β + (M : ℝ) * ((1 / 2 - β) / (M : ℝ)) = 1 / 2 := by field_simp [hM_pos.ne']; ring
    unfold gridT2; nlinarith
  have ht_lt : gridT2 β M j < gridT2 β M (j + 1) := by unfold gridT2; push_cast; linarith
  refine ⟨lt_of_lt_of_le hβ_pos ht_ge, ht_lt, ht_ge, ht1_le, ?_, min_le_left _ _, ?_⟩
  · unfold gridZ2
    exact le_min ((min_le_left _ _).trans ht_ge) ((min_le_right _ _).trans (by linarith))
  · have h := min_le_right (gridT2 β M j) (1 - 2 * δ - gridT2 β M (j + 1))
    unfold gridZ2; linarith

private lemma grid_props_T3 {α β₃ δ : ℝ} {M : ℕ}
    (hα : 0 < α) (hαβ : α < β₃) (hβ₃_le : β₃ ≤ 1 / 3) (hδ_64 : δ ≤ 1 / 64)
    (hM1 : 1 ≤ M) (hM64 : 1 / (M : ℝ) ≤ 1 / 64) :
    ∀ i < M, ∀ j < M,
      0 < gridA3 α β₃ M i ∧ gridA3 α β₃ M i < gridB3 α β₃ M i ∧
      α ≤ gridA3 α β₃ M i ∧ gridB3 α β₃ M i ≤ β₃ ∧
      0 < gridC3 α β₃ M i j ∧ gridC3 α β₃ M i j < gridD3 α β₃ M i j ∧
      gridA3 α β₃ M i ≤ gridC3 α β₃ M i j ∧ gridD3 α β₃ M i j ≤ (1 - gridA3 α β₃ M i) / 2 ∧
      min α (1 / 4) ≤ gridZ3 α β₃ δ M i j ∧ gridZ3 α β₃ δ M i j ≤ gridC3 α β₃ M i j ∧
      gridZ3 α β₃ δ M i j + δ ≤ (1 - δ) - gridB3 α β₃ M i - gridD3 α β₃ M i j := by
  intro i hi j hj
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hh₃_pos : 0 < (β₃ - α) / (M : ℝ) := div_pos (by linarith) hM_pos
  have hi1 : ((i + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hi
  have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
  have ha_ge : α ≤ gridA3 α β₃ M i := by unfold gridA3; exact le_add_of_nonneg_right (by positivity)
  have hb_le : gridB3 α β₃ M i ≤ β₃ := by
    have hM_eq : α + (M : ℝ) * ((β₃ - α) / (M : ℝ)) = β₃ := by field_simp [hM_pos.ne']; ring
    unfold gridB3 gridA3; nlinarith
  have hab_lt : gridA3 α β₃ M i < gridB3 α β₃ M i := by unfold gridB3 gridA3; push_cast; linarith
  have hai_lt3 : gridA3 α β₃ M i < 1 / 3 := lt_of_lt_of_le hab_lt (hb_le.trans hβ₃_le)
  have hw_pos : 0 < ((1 - gridA3 α β₃ M i) / 2 - gridA3 α β₃ M i) / (M : ℝ) := div_pos (by linarith) hM_pos
  have hc_ge : gridA3 α β₃ M i ≤ gridC3 α β₃ M i j := by unfold gridC3; exact le_add_of_nonneg_right (by positivity)
  have hd_le : gridD3 α β₃ M i j ≤ (1 - gridA3 α β₃ M i) / 2 := by
    have hM_eq : gridA3 α β₃ M i + (M : ℝ) * (((1 - gridA3 α β₃ M i) / 2 - gridA3 α β₃ M i) / (M : ℝ)) =
        (1 - gridA3 α β₃ M i) / 2 := by field_simp [hM_pos.ne']; ring
    unfold gridD3 gridC3; nlinarith
  have hcd_lt : gridC3 α β₃ M i j < gridD3 α β₃ M i j := by unfold gridD3 gridC3; push_cast; linarith
  have hh₃_le64 : (β₃ - α) / (M : ℝ) ≤ 1 / 64 := by
    calc (β₃ - α) / (M : ℝ) = (β₃ - α) * (1 / (M : ℝ)) := by ring
      _ ≤ 1 * (1 / 64) := mul_le_mul (by linarith) hM64 (by positivity) zero_le_one
      _ = 1 / 64 := one_mul _
  have hbi_step : gridB3 α β₃ M i = gridA3 α β₃ M i + (β₃ - α) / (M : ℝ) := by
    unfold gridB3 gridA3; push_cast; ring
  have hsum_bd : gridB3 α β₃ M i + gridD3 α β₃ M i j ≤ 2 / 3 + 1 / 64 := by linarith
  refine ⟨lt_of_lt_of_le hα ha_ge, hab_lt, ha_ge, hb_le, lt_of_lt_of_le hα (ha_ge.trans hc_ge),
    hcd_lt, hc_ge, hd_le, ?_, min_le_left _ _, ?_⟩
  · unfold gridZ3
    exact le_min ((min_le_left _ _).trans (ha_ge.trans hc_ge)) ((min_le_right _ _).trans (by linarith))
  · have h := min_le_right (gridC3 α β₃ M i j) (1 - 2 * δ - gridB3 α β₃ M i - gridD3 α β₃ M i j)
    unfold gridZ3; linarith

private lemma grid_T2_approx_le {α β δ ε_uc δ_uc : ℝ} {M : ℕ}
    (hα : 0 < α) (hβ_pos : 0 < β) (hα_le_β : α ≤ β) (hβ : β ≤ 1 / 2)
    (hδ_pos : 0 < δ) (hδ_64 : δ ≤ 1 / 64) (hδ_uc : δ ≤ δ_uc / 3)
    (hM1 : 1 ≤ M) (hM64 : 1 / (M : ℝ) ≤ 1 / 64) (hMuc : 1 / (M : ℝ) < δ_uc / 3)
    (hε_uc : 0 < ε_uc) (_hδuc_pos : 0 < δ_uc)
    (hδuc : ∀ x ∈ Set.Icc α (1 / 2) ×ˢ Set.Icc (1 / 4) 1,
      ∀ y ∈ Set.Icc α (1 / 2) ×ˢ Set.Icc (1 / 4) 1,
      dist x y < δ_uc → dist (u_F (x.2 / x.1) / x.2) (u_F (y.2 / y.1) / y.2) < ε_uc) :
    (if β < 1 / 2 then
       ∑ j ∈ Finset.range M,
         ∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)),
           (1 / u₁) * (u_F (((1 - δ) - u₁) / gridZ2 β δ M j) / ((1 - δ) - u₁))
     else 0) ≤
    (∫ u₁ in β..(1 / 2 : ℝ), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁))) + (1 / 2 - β) * (ε_uc / α) := by
  split_ifs with hβ_lt
  · have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hg0_cont : ContinuousOn (fun u₁ => u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁))) (Set.Icc β (1 / 2)) := by
      refine ContinuousOn.div ?_ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
      · refine u_F_continuousOn.comp
          ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_
        intro x hx; change 0 < (1 - x) / x; exact div_pos (by linarith [hx.2]) (by linarith [hx.1])
      · intro x hx; change x * (1 - x) ≠ 0; exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
    have hsplit0 := intervalIntegral_sum_uniform_grid M hβ hM1 hg0_cont
    dsimp only at hsplit0
    have hh₂_le64 : (1 / 2 - β) / (M : ℝ) ≤ 1 / 64 := by
      calc (1 / 2 - β) / (M : ℝ) = (1 / 2 - β) * (1 / (M : ℝ)) := by ring
        _ ≤ 1 * (1 / 64) := mul_le_mul (by linarith) hM64 (by positivity) zero_le_one
        _ = 1 / 64 := one_mul _
    have hh₂_uc : (1 / 2 - β) / (M : ℝ) < δ_uc / 3 := by
      calc (1 / 2 - β) / (M : ℝ) = (1 / 2 - β) * (1 / (M : ℝ)) := by ring
        _ ≤ 1 * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < δ_uc / 3 := by rwa [one_mul]
    have hterm_le : ∀ j ∈ Finset.range M,
        ∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)),
          (1 / u₁) * (u_F (((1 - δ) - u₁) / gridZ2 β δ M j) / ((1 - δ) - u₁)) ≤
        (∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁))) +
          (gridT2 β M (j + 1) - gridT2 β M j) * (ε_uc / α) := by
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      obtain ⟨ht_pos, ht_lt, ht_ge, ht1_le, hz_ge, hz_le_t, hz_rem⟩ :=
        grid_props_T2 hβ_pos hβ_lt hδ_64 hM1 j hjM
      have hz_pos : 0 < gridZ2 β δ M j := lt_of_lt_of_le (lt_min hβ_pos (by norm_num)) hz_ge
      have hstep_j : gridT2 β M (j + 1) - gridT2 β M j = (1 / 2 - β) / (M : ℝ) := by
        unfold gridT2; push_cast; ring
      have hpt : ∀ u₁ ∈ Set.Icc (gridT2 β M j) (gridT2 β M (j + 1)),
          (1 / u₁) * (u_F (((1 - δ) - u₁) / gridZ2 β δ M j) / ((1 - δ) - u₁)) ≤
            u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁)) + ε_uc / α := by
        intro u₁ hu₁
        have hu₁_pos : 0 < u₁ := lt_of_lt_of_le ht_pos hu₁.1
        have hrem_pos : 0 < (1 - δ) - u₁ := by linarith [hu₁.2]
        have hcollapse : u_F (((1 - δ) - u₁) / gridZ2 β δ M j) = u_F (((1 - δ) - u₁) / gridT2 β M j) := by
          refine u_F_min_cutoff_eq ht_pos hz_le_t hz_pos hrem_pos fun hlt => ?_
          have hz_eq : gridZ2 β δ M j = 1 - 2 * δ - gridT2 β M (j + 1) := by
            unfold gridZ2 at hlt ⊢
            rcases min_cases (gridT2 β M j) (1 - 2 * δ - gridT2 β M (j + 1)) with ⟨heq, _⟩ | ⟨heq, _⟩
            · exfalso; linarith
            · exact heq
          have hz_ge7 : 7 / 16 ≤ gridZ2 β δ M j := by rw [hz_eq]; linarith
          have hrem_ub : (1 - δ) - u₁ ≤ gridZ2 β δ M j + δ + (1 / 2 - β) / (M : ℝ) := by
            rw [hz_eq]; linarith [hu₁.1, hstep_j]
          linarith
        rw [hcollapse]
        have hmem1 : (gridT2 β M j, (1 - δ) - u₁) ∈ Set.Icc α (1 / 2) ×ˢ Set.Icc (1 / 4) 1 :=
          ⟨⟨hα_le_β.trans ht_ge, ht_lt.le.trans ht1_le⟩, ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩⟩
        have hmem2 : (u₁, 1 - u₁) ∈ Set.Icc α (1 / 2) ×ˢ Set.Icc (1 / 4) 1 :=
          ⟨⟨hα_le_β.trans (ht_ge.trans hu₁.1), hu₁.2.trans ht1_le⟩, ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩⟩
        have hdist : dist (gridT2 β M j, (1 - δ) - u₁) (u₁, 1 - u₁) < δ_uc := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          refine ⟨?_, ?_⟩
          · rw [abs_of_nonpos (by linarith [hu₁.1])]; linarith [hu₁.2, hstep_j]
          · rw [show ((1 - δ) - u₁) - (1 - u₁) = -δ by ring, abs_neg, abs_of_pos hδ_pos]; linarith
        have hdiff := (Real.dist_eq _ _ ▸ hδuc _ hmem1 _ hmem2 hdist).le
        have hle1 : u_F (((1 - δ) - u₁) / gridT2 β M j) / ((1 - δ) - u₁) ≤
            u_F ((1 - u₁) / u₁) / (1 - u₁) + ε_uc := by linarith [(abs_le.mp hdiff).2]
        have hmul := mul_le_mul_of_nonneg_left hle1 (one_div_nonneg.mpr hu₁_pos.le)
        have hinv_le : (1 / u₁) * ε_uc ≤ ε_uc / α := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left hε_uc.le hα (hα_le_β.trans (ht_ge.trans hu₁.1))
        have hid : (1 / u₁) * (u_F ((1 - u₁) / u₁) / (1 - u₁)) = u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁)) := by
          rw [one_div_mul_eq_div, div_right_comm, div_div]
        linarith
      have hi_lhs : IntervalIntegrable
          (fun u₁ => (1 / u₁) * (u_F (((1 - δ) - u₁) / gridZ2 β δ M j) / ((1 - δ) - u₁)))
          volume (gridT2 β M j) (gridT2 β M (j + 1)) := by
        refine (ContinuousOn.mul (continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_).intervalIntegrable_of_Icc ht_lt.le
        refine ContinuousOn.div (u_F_continuousOn.comp ((continuousOn_const.sub continuousOn_id).div_const _) ?_)
          (continuousOn_const.sub continuousOn_id) ?_
        · intro x hx; change 0 < ((1 - δ) - x) / gridZ2 β δ M j; exact div_pos (by linarith [hx.2]) hz_pos
        · intro x hx; change (1 - δ) - x ≠ 0; linarith [hx.2]
      have hi_r0 : IntervalIntegrable (fun u₁ => u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁)))
          volume (gridT2 β M j) (gridT2 β M (j + 1)) :=
        (hg0_cont.mono (Set.Icc_subset_Icc ht_ge ht1_le)).intervalIntegrable_of_Icc ht_lt.le
      have hmono := intervalIntegral.integral_mono_on ht_lt.le hi_lhs (hi_r0.add intervalIntegrable_const) hpt
      rw [intervalIntegral.integral_add hi_r0 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact hmono
    have hsum := Finset.sum_le_sum hterm_le
    rw [Finset.sum_add_distrib] at hsum
    have hsum0 : ∑ j ∈ Finset.range M, ∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁)) =
        ∫ u₁ in β..(1 / 2 : ℝ), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁)) := by
      unfold gridT2; exact hsplit0.symm
    have hsum_err : ∑ j ∈ Finset.range M, (gridT2 β M (j + 1) - gridT2 β M j) * (ε_uc / α) =
        (1 / 2 - β) * (ε_uc / α) := by
      have hstep : ∀ j : ℕ, (gridT2 β M (j + 1) - gridT2 β M j) * (ε_uc / α) =
          ((1 / 2 - β) / (M : ℝ)) * (ε_uc / α) := fun j => by
        congr 1; unfold gridT2; push_cast; ring
      simp_rw [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hM_pos.ne']
    rw [hsum0, hsum_err] at hsum
    exact hsum
  · have hβ_eq : β = 1 / 2 := by linarith
    rw [hβ_eq, intervalIntegral.integral_same]; norm_num

private lemma grid_T3_approx_le {α β₃ δ ε_uc δ_uc B_strip : ℝ} {M : ℕ}
    (hα : 0 < α) (hαβ : α < β₃) (hβ₃_le : β₃ ≤ 1 / 3)
    (hδ_pos : 0 < δ) (hδ_64 : δ ≤ 1 / 64) (hδ_uc : δ ≤ δ_uc / 3)
    (hM1 : 1 ≤ M) (hM64 : 1 / (M : ℝ) ≤ 1 / 64) (hMuc : 1 / (M : ℝ) < δ_uc / 3)
    (hε_uc : 0 < ε_uc) (_hδuc_pos : 0 < δ_uc)
    (hBs_eq : B_strip = 1 / (α * min α (1 / 4)))
    (hδuc : ∀ x ∈ Set.Icc α (1 / 2) ×ˢ Set.Icc (1 / 4) 1,
      ∀ y ∈ Set.Icc α (1 / 2) ×ˢ Set.Icc (1 / 4) 1,
      dist x y < δ_uc → dist (u_F (x.2 / x.1) / x.2) (u_F (y.2 / y.1) / y.2) < ε_uc) :
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
       ∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
         ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
           (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂))) ≤
    (∫ u₁ in α..β₃,
      (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) +
    (β₃ - α) * ((1 / α) * ((3 / 2) * ((β₃ - α) / (M : ℝ)) * B_strip + ε_uc / α)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hBs_pos : 0 < B_strip := by rw [hBs_eq]; positivity
  set h₃ : ℝ := (β₃ - α) / (M : ℝ)
  have hh₃_pos : 0 < h₃ := div_pos (by linarith) hM_pos
  have hh₃_le64 : h₃ ≤ 1 / 64 := by
    calc h₃ = (β₃ - α) * (1 / (M : ℝ)) := by dsimp [h₃]; ring
      _ ≤ 1 * (1 / 64) := mul_le_mul (by linarith) hM64 (by positivity) zero_le_one
      _ = 1 / 64 := one_mul _
  have hinner0_eq : ∀ u₁ ∈ Set.Icc α β₃,
      (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) =
      u_f ((1 - u₁) / u₁) / (u₁ * (1 - u₁)) := by
    intro u₁ hu₁
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hα hu₁.1
    have hu₁_le : u₁ ≤ (1 - u₁) / 2 := by linarith [hu₁.2]
    have h1u_ne : 1 - u₁ ≠ 0 := by linarith [hu₁.2]
    have h1 := integral_u_F_div_sub_eq hu₁_pos hu₁_le (by linarith : 2 * ((1 - u₁) / 2) ≤ 1 - u₁)
    have htwo : (1 - u₁) / ((1 - u₁) / 2) = 2 := by field_simp [h1u_ne]
    rw [h1, htwo, u_f_le_two le_rfl, sub_zero]
    field_simp [hu₁_pos.ne', h1u_ne]
  have hg3_cont : ContinuousOn
      (fun u₁ => (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)))
      (Set.Icc α β₃) := by
    have huf_cont : ContinuousOn (fun u₁ => u_f ((1 - u₁) / u₁) / (u₁ * (1 - u₁))) (Set.Icc α β₃) := by
      refine ContinuousOn.div ?_ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
      · refine u_f_continuousOn.comp
          ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_
        intro x hx; change 0 < (1 - x) / x; exact div_pos (by linarith [hx.2]) (by linarith [hx.1])
      · intro x hx; change x * (1 - x) ≠ 0; exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
    exact huf_cont.congr fun u₁ hu₁ => hinner0_eq u₁ hu₁
  have hsplit3 := intervalIntegral_sum_uniform_grid M hαβ.le hM1 hg3_cont
  dsimp only at hsplit3
  have hrow_le : ∀ i ∈ Finset.range M,
      ∑ j ∈ Finset.range M,
        ∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
          ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
            (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂)) ≤
      (∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i),
        (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) +
      h₃ * ((1 / α) * ((3 / 2) * h₃ * B_strip + ε_uc / α)) := by
    intro i hi
    have hiM : i < M := Finset.mem_range.mp hi
    obtain ⟨ha_pos, hab_lt, ha_ge, hb_le, _, _, _, _, _, _, _⟩ :=
      grid_props_T3 hα hαβ hβ₃_le hδ_64 hM1 hM64 i hiM 0 (by omega)
    have hab_step : gridB3 α β₃ M i - gridA3 α β₃ M i = h₃ := by
      unfold gridB3 gridA3; dsimp [h₃]; push_cast; ring
    have hai_lt3 : gridA3 α β₃ M i < 1 / 3 := lt_of_lt_of_le hab_lt (hb_le.trans hβ₃_le)
    set w_i : ℝ := ((1 - gridA3 α β₃ M i) / 2 - gridA3 α β₃ M i) / (M : ℝ)
    have hw_le64 : w_i ≤ 1 / 64 := by
      calc w_i = ((1 - gridA3 α β₃ M i) / 2 - gridA3 α β₃ M i) * (1 / (M : ℝ)) := by dsimp [w_i]; ring
        _ ≤ 1 * (1 / 64) := mul_le_mul (by linarith) hM64 (by positivity) zero_le_one
        _ = 1 / 64 := one_mul _
    have hw_uc : w_i < δ_uc / 3 := by
      calc w_i = ((1 - gridA3 α β₃ M i) / 2 - gridA3 α β₃ M i) * (1 / (M : ℝ)) := by dsimp [w_i]; ring
        _ ≤ 1 * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < δ_uc / 3 := by rwa [one_mul]
    have hint_ij : ∀ j ∈ Finset.range M,
        IntervalIntegrable (fun u₁ => (1 / u₁) *
          ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
            (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂)))
        volume (gridA3 α β₃ M i) (gridB3 α β₃ M i) := by
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      obtain ⟨_, _, _, _, hc_pos, hcd_lt, _, _, hz_ge, _, hz_rem⟩ :=
        grid_props_T3 hα hαβ hβ₃_le hδ_64 hM1 hM64 i hiM j hjM
      have hz_pos : 0 < gridZ3 α β₃ δ M i j := lt_of_lt_of_le (lt_min hα (by norm_num)) hz_ge
      have hH_cont : ContinuousOn (fun r => u_F (r / gridZ3 α β₃ δ M i j) / r)
          (Set.Icc (((1 - δ) - gridB3 α β₃ M i) - gridD3 α β₃ M i j)
            (((1 - δ) - gridA3 α β₃ M i) - gridC3 α β₃ M i j)) := by
        refine ContinuousOn.div (u_F_continuousOn.comp (continuousOn_id.div_const _) ?_) continuousOn_id ?_
        · intro r hr; change 0 < r / gridZ3 α β₃ δ M i j; exact div_pos (by linarith [hr.1]) hz_pos
        · intro r hr; change r ≠ 0; linarith [hr.1]
      have hbox : ∀ ab ∈ [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)], 0 < ab.1 ∧ ab.1 < ab.2 := by
        intro ab hab; simp only [List.mem_singleton] at hab; subst hab; exact ⟨hc_pos, hcd_lt⟩
      have hconv := continuousOn_iterLogIntegral [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)]
        ((1 - δ) - gridB3 α β₃ M i) ((1 - δ) - gridA3 α β₃ M i) hbox (by simpa using hH_cont)
      have hcomp : ContinuousOn
          (fun u₁ => (1 / u₁) * iterLogIntegral (fun r => u_F (r / gridZ3 α β₃ δ M i j) / r)
            [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)] ((1 - δ) - u₁))
          (Set.Icc (gridA3 α β₃ M i) (gridB3 α β₃ M i)) :=
        (continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]).mul
          (hconv.comp (continuousOn_const.sub continuousOn_id) fun x hx =>
            ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      exact (hcomp.congr fun u₁ _ => by simp [iterLogIntegral, sub_sub]).intervalIntegrable_of_Icc hab_lt.le
    let F_j : ℕ → ℝ → ℝ := fun j u₁ =>
      (1 / u₁) * ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
        (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂))
    have hfin_sum : ∀ (S : Finset ℕ),
        (∀ j ∈ S, IntervalIntegrable (F_j j) volume (gridA3 α β₃ M i) (gridB3 α β₃ M i)) →
        (IntervalIntegrable (fun u₁ => ∑ j ∈ S, F_j j u₁) volume (gridA3 α β₃ M i) (gridB3 α β₃ M i) ∧
          ∑ j ∈ S, ∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), F_j j u₁ =
            ∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), ∑ j ∈ S, F_j j u₁) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; exact ⟨by simp, by simp⟩
      | insert a s has ih =>
        intro hS
        have ha_i := hS a (Finset.mem_insert_self a s)
        obtain ⟨hs_int, hs_eq⟩ := ih fun j hj => hS j (Finset.mem_insert_of_mem hj)
        refine ⟨(ha_i.add hs_int).congr fun u₁ _ => (Finset.sum_insert has).symm, ?_⟩
        rw [Finset.sum_insert has, hs_eq, ← intervalIntegral.integral_add ha_i hs_int]
        exact intervalIntegral.integral_congr fun u₁ _ => (Finset.sum_insert has).symm
    obtain ⟨hi_sum, hsum_eq_int⟩ := hfin_sum (Finset.range M) hint_ij
    rw [hsum_eq_int]
    have hpt_u1 : ∀ u₁ ∈ Set.Icc (gridA3 α β₃ M i) (gridB3 α β₃ M i),
        ∑ j ∈ Finset.range M,
          (1 / u₁) * ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
            (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂)) ≤
        (1 / u₁) * (∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) +
          (1 / α) * ((3 / 2) * h₃ * B_strip + ε_uc / α) := by
      intro u₁ hu₁
      have hu₁_pos : 0 < u₁ := lt_of_lt_of_le ha_pos hu₁.1
      have hu₁_le_mid : u₁ ≤ (1 - u₁) / 2 := by linarith [hu₁.2, hb_le, hβ₃_le]
      have hmid_le : (1 - u₁) / 2 ≤ (1 - gridA3 α β₃ M i) / 2 := by linarith [hu₁.1]
      have hrem1_pos : ∀ u₂ ∈ Set.Icc (gridA3 α β₃ M i) ((1 - gridA3 α β₃ M i) / 2),
          1 / 4 ≤ 1 - u₁ - u₂ := by
        intro u₂ hu₂; linarith [hu₁.2, hab_step, hu₂.2, hai_lt3, hh₃_le64]
      have hG0_cont : ContinuousOn (fun u₂ => u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)))
          (Set.Icc (gridA3 α β₃ M i) ((1 - gridA3 α β₃ M i) / 2)) := by
        refine ContinuousOn.div ?_ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
        · refine u_F_continuousOn.comp
            ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun x hx => by
              change x ≠ 0; linarith [hx.1, ha_pos]) ?_
          intro x hx; change 0 < (1 - u₁ - x) / x
          exact div_pos (by linarith [hrem1_pos x hx]) (by linarith [hx.1, ha_pos])
        · intro x hx; change x * (1 - u₁ - x) ≠ 0
          exact mul_ne_zero (by linarith [hx.1, ha_pos]) (by linarith [hrem1_pos x hx])
      have hG0_split := intervalIntegral_sum_uniform_grid M (by linarith : gridA3 α β₃ M i ≤ (1 - gridA3 α β₃ M i) / 2) hM1 hG0_cont
      dsimp only at hG0_split
      have hj_le : ∀ j ∈ Finset.range M,
          ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
            (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂)) ≤
          (∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) +
            (gridD3 α β₃ M i j - gridC3 α β₃ M i j) * (ε_uc / α) := by
        intro j hj
        have hjM : j < M := Finset.mem_range.mp hj
        obtain ⟨_, _, _, _, hc_pos, hcd_lt, hc_ge_ai, hd_le_top, hz_ge, hz_le_c, hz_rem⟩ :=
          grid_props_T3 hα hαβ hβ₃_le hδ_64 hM1 hM64 i hiM j hjM
        have hz_pos : 0 < gridZ3 α β₃ δ M i j := lt_of_lt_of_le (lt_min hα (by norm_num)) hz_ge
        have hcd_step : gridD3 α β₃ M i j - gridC3 α β₃ M i j = w_i := by
          unfold gridD3 gridC3; dsimp [w_i]; push_cast; ring
        have hpt2 : ∀ u₂ ∈ Set.Icc (gridC3 α β₃ M i j) (gridD3 α β₃ M i j),
            (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂)) ≤
            u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) + ε_uc / α := by
          intro u₂ hu₂
          have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hc_pos hu₂.1
          have hrem_pos : 0 < (1 - δ) - u₁ - u₂ := by linarith [hu₁.2, hu₂.2]
          have hsum_bd : gridB3 α β₃ M i + gridD3 α β₃ M i j ≤ 2 / 3 + 1 / 64 := by
            linarith [hab_step, hd_le_top, hai_lt3, hh₃_le64]
          have hcollapse : u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) =
              u_F (((1 - δ) - u₁ - u₂) / gridC3 α β₃ M i j) := by
            refine u_F_min_cutoff_eq hc_pos hz_le_c hz_pos hrem_pos fun hlt => ?_
            have hz_eq : gridZ3 α β₃ δ M i j = 1 - 2 * δ - gridB3 α β₃ M i - gridD3 α β₃ M i j := by
              unfold gridZ3 at hlt ⊢
              rcases min_cases (gridC3 α β₃ M i j) (1 - 2 * δ - gridB3 α β₃ M i - gridD3 α β₃ M i j) with
                ⟨heq, _⟩ | ⟨heq, _⟩
              · exfalso; linarith
              · exact heq
            have hz_ge4 : 1 / 4 ≤ gridZ3 α β₃ δ M i j := by rw [hz_eq]; linarith
            have hrem_ub : (1 - δ) - u₁ - u₂ ≤ gridZ3 α β₃ δ M i j + δ + h₃ + w_i := by
              rw [hz_eq]; linarith [hu₁.1, hu₂.1, hab_step, hcd_step]
            linarith
          rw [hcollapse]
          have hu₂_mem_big : u₂ ∈ Set.Icc (gridA3 α β₃ M i) ((1 - gridA3 α β₃ M i) / 2) :=
            ⟨hc_ge_ai.trans hu₂.1, hu₂.2.trans hd_le_top⟩
          have hmem1 : (gridC3 α β₃ M i j, (1 - δ) - u₁ - u₂) ∈ Set.Icc α (1 / 2) ×ˢ Set.Icc (1 / 4) 1 :=
            ⟨⟨ha_ge.trans hc_ge_ai, hcd_lt.le.trans (hd_le_top.trans (by linarith))⟩,
              ⟨by linarith [hu₁.2, hu₂.2], by linarith [hu₁.1, hu₂.1]⟩⟩
          have hmem2 : (u₂, 1 - u₁ - u₂) ∈ Set.Icc α (1 / 2) ×ˢ Set.Icc (1 / 4) 1 :=
            ⟨⟨ha_ge.trans hu₂_mem_big.1, hu₂_mem_big.2.trans (by linarith)⟩,
              ⟨hrem1_pos u₂ hu₂_mem_big, by linarith [hu₁.1, hu₂_mem_big.1]⟩⟩
          have hdist : dist (gridC3 α β₃ M i j, (1 - δ) - u₁ - u₂) (u₂, 1 - u₁ - u₂) < δ_uc := by
            rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
            refine ⟨?_, ?_⟩
            · rw [abs_of_nonpos (by linarith [hu₂.1])]; linarith [hu₂.2, hcd_step]
            · rw [show ((1 - δ) - u₁ - u₂) - (1 - u₁ - u₂) = -δ by ring, abs_neg, abs_of_pos hδ_pos]; linarith
          have hdiff := (Real.dist_eq _ _ ▸ hδuc _ hmem1 _ hmem2 hdist).le
          have hle1 : u_F (((1 - δ) - u₁ - u₂) / gridC3 α β₃ M i j) / ((1 - δ) - u₁ - u₂) ≤
              u_F ((1 - u₁ - u₂) / u₂) / (1 - u₁ - u₂) + ε_uc := by linarith [(abs_le.mp hdiff).2]
          have hmul := mul_le_mul_of_nonneg_left hle1 (one_div_nonneg.mpr hu₂_pos.le)
          have hinv_le : (1 / u₂) * ε_uc ≤ ε_uc / α := by
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_left hε_uc.le hα (ha_ge.trans hu₂_mem_big.1)
          have hid : (1 / u₂) * (u_F ((1 - u₁ - u₂) / u₂) / (1 - u₁ - u₂)) =
              u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) := by
            rw [one_div_mul_eq_div, div_right_comm, div_div]
          linarith
        have hi_l : IntervalIntegrable
            (fun u₂ => (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂)))
            volume (gridC3 α β₃ M i j) (gridD3 α β₃ M i j) := by
          refine (ContinuousOn.mul (continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_).intervalIntegrable_of_Icc hcd_lt.le
          refine ContinuousOn.div (u_F_continuousOn.comp ((continuousOn_const.sub continuousOn_id).div_const _) ?_)
            (continuousOn_const.sub continuousOn_id) ?_
          · intro x hx; change 0 < ((1 - δ - u₁) - x) / gridZ3 α β₃ δ M i j; exact div_pos (by linarith [hu₁.2, hx.2]) hz_pos
          · intro x hx; change (1 - δ - u₁) - x ≠ 0; linarith [hu₁.2, hx.2]
        have hi_r0 : IntervalIntegrable
            (fun u₂ => u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)))
            volume (gridC3 α β₃ M i j) (gridD3 α β₃ M i j) :=
          (hG0_cont.mono (Set.Icc_subset_Icc hc_ge_ai hd_le_top)).intervalIntegrable_of_Icc hcd_lt.le
        have hmono := intervalIntegral.integral_mono_on hcd_lt.le hi_l (hi_r0.add intervalIntegrable_const) hpt2
        rw [intervalIntegral.integral_add hi_r0 intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul] at hmono
        exact hmono
      rw [← Finset.mul_sum]
      have hsum_j := Finset.sum_le_sum hj_le
      rw [Finset.sum_add_distrib] at hsum_j
      have hsum_G0 : ∑ j ∈ Finset.range M,
          ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) =
          ∫ u₂ in (gridA3 α β₃ M i)..((1 - gridA3 α β₃ M i) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) := by
        unfold gridD3 gridC3; exact hG0_split.symm
      have hsum_w : ∑ j ∈ Finset.range M, (gridD3 α β₃ M i j - gridC3 α β₃ M i j) * (ε_uc / α) =
          ((1 - gridA3 α β₃ M i) / 2 - gridA3 α β₃ M i) * (ε_uc / α) := by
        have hstep : ∀ j : ℕ, (gridD3 α β₃ M i j - gridC3 α β₃ M i j) * (ε_uc / α) = w_i * (ε_uc / α) := fun j => by
          congr 1; unfold gridD3 gridC3; dsimp [w_i]; push_cast; ring
        simp_rw [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [w_i]; field_simp [hM_pos.ne']
      rw [hsum_G0, hsum_w] at hsum_j
      have hi_s1 : IntervalIntegrable (fun u₂ => u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)))
          volume (gridA3 α β₃ M i) u₁ :=
        (hG0_cont.mono (Set.Icc_subset_Icc le_rfl (hu₁_le_mid.trans hmid_le))).intervalIntegrable_of_Icc hu₁.1
      have hi_s2 : IntervalIntegrable (fun u₂ => u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)))
          volume u₁ ((1 - u₁) / 2) :=
        (hG0_cont.mono (Set.Icc_subset_Icc hu₁.1 hmid_le)).intervalIntegrable_of_Icc hu₁_le_mid
      have hi_s3 : IntervalIntegrable (fun u₂ => u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)))
          volume ((1 - u₁) / 2) ((1 - gridA3 α β₃ M i) / 2) :=
        (hG0_cont.mono (Set.Icc_subset_Icc (hu₁.1.trans hu₁_le_mid) le_rfl)).intervalIntegrable_of_Icc hmid_le
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals hi_s1 hi_s2
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals (hi_s1.trans hi_s2) hi_s3
      have hG0_ub : ∀ u₂ ∈ Set.Icc (gridA3 α β₃ M i) ((1 - gridA3 α β₃ M i) / 2),
          u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) ≤ B_strip := by
        intro u₂ hu₂
        have hu₂_ge : α ≤ u₂ := ha_ge.trans hu₂.1
        have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hα hu₂_ge
        have hr_ge4 : 1 / 4 ≤ 1 - u₁ - u₂ := hrem1_pos u₂ hu₂
        by_cases hs1 : 1 ≤ (1 - u₁ - u₂) / u₂
        · calc u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))
              ≤ ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) :=
                div_le_div_of_nonneg_right (u_F_le_self hs1) (by positivity)
            _ = 1 / (u₂ * u₂) := by field_simp [hu₂_pos.ne', (by linarith : 1 - u₁ - u₂ ≠ 0)]
            _ ≤ B_strip := by
                rw [hBs_eq]
                exact one_div_le_one_div_of_le (by positivity)
                  (mul_le_mul hu₂_ge ((min_le_left _ _).trans hu₂_ge) (by positivity) hu₂_pos.le)
        · push Not at hs1
          rw [u_F_on_zero_three (div_pos (by linarith) hu₂_pos) (by linarith), hBs_eq]
          exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul hu₂_ge ((min_le_right α (1 / 4)).trans hr_ge4) (by positivity) hu₂_pos.le)
      have hs1_bd : ∫ u₂ in (gridA3 α β₃ M i)..u₁, u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) ≤
          h₃ * B_strip := by
        have hm := intervalIntegral.integral_mono_on hu₁.1 hi_s1 intervalIntegrable_const fun u₂ hu₂ =>
          hG0_ub u₂ ⟨hu₂.1, hu₂.2.trans (hu₁_le_mid.trans hmid_le)⟩
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        have hlen1 : u₁ - gridA3 α β₃ M i ≤ h₃ := by linarith [hu₁.2, hab_step]
        exact hm.trans (mul_le_mul_of_nonneg_right hlen1 hBs_pos.le)
      have hs3_bd : ∫ u₂ in ((1 - u₁) / 2)..((1 - gridA3 α β₃ M i) / 2),
          u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) ≤ (h₃ / 2) * B_strip := by
        have hm := intervalIntegral.integral_mono_on hmid_le hi_s3 intervalIntegrable_const fun u₂ hu₂ =>
          hG0_ub u₂ ⟨(hu₁.1.trans hu₁_le_mid).trans hu₂.1, hu₂.2⟩
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        have hlen3 : (1 - gridA3 α β₃ M i) / 2 - (1 - u₁) / 2 ≤ h₃ / 2 := by linarith [hu₁.2, hab_step]
        exact hm.trans (mul_le_mul_of_nonneg_right hlen3 hBs_pos.le)
      have hlen_le1 : ((1 - gridA3 α β₃ M i) / 2 - gridA3 α β₃ M i) * (ε_uc / α) ≤ ε_uc / α :=
        mul_le_of_le_one_left (by positivity) (by linarith)
      have htot_inner :
          ∑ j ∈ Finset.range M,
            ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
              (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂)) ≤
          (∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) +
            ((3 / 2) * h₃ * B_strip + ε_uc / α) := by
        calc ∑ j ∈ Finset.range M,
              ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
                (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂))
            ≤ (∫ u₂ in (gridA3 α β₃ M i)..((1 - gridA3 α β₃ M i) / 2),
                u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) +
              ((1 - gridA3 α β₃ M i) / 2 - gridA3 α β₃ M i) * (ε_uc / α) := hsum_j
          _ = (∫ u₂ in (gridA3 α β₃ M i)..u₁, u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) +
              (∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) +
              (∫ u₂ in ((1 - u₁) / 2)..((1 - gridA3 α β₃ M i) / 2),
                u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) +
              ((1 - gridA3 α β₃ M i) / 2 - gridA3 α β₃ M i) * (ε_uc / α) := by
                rw [← hadj2, ← hadj1]
          _ ≤ h₃ * B_strip +
              (∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) +
              (h₃ / 2) * B_strip + ε_uc / α := by
                gcongr
          _ = (∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) +
              ((3 / 2) * h₃ * B_strip + ε_uc / α) := by ring
      have hmul1 := mul_le_mul_of_nonneg_left htot_inner (one_div_nonneg.mpr hu₁_pos.le)
      rw [mul_add] at hmul1
      have hinv_u1 : 1 / u₁ ≤ 1 / α := one_div_le_one_div_of_le hα (ha_ge.trans hu₁.1)
      have herr_mul : (1 / u₁) * ((3 / 2) * h₃ * B_strip + ε_uc / α) ≤
          (1 / α) * ((3 / 2) * h₃ * B_strip + ε_uc / α) :=
        mul_le_mul_of_nonneg_right hinv_u1 (by positivity)
      exact hmul1.trans (add_le_add_right herr_mul _)
    have hi_r0 : IntervalIntegrable
        (fun u₁ => (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)))
        volume (gridA3 α β₃ M i) (gridB3 α β₃ M i) :=
      (hg3_cont.mono (Set.Icc_subset_Icc ha_ge hb_le)).intervalIntegrable_of_Icc hab_lt.le
    have hmono := intervalIntegral.integral_mono_on hab_lt.le hi_sum (hi_r0.add intervalIntegrable_const) hpt_u1
    rw [intervalIntegral.integral_add hi_r0 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hab_step] at hmono
    exact hmono
  have hsum_i := Finset.sum_le_sum hrow_le
  rw [Finset.sum_add_distrib] at hsum_i
  have hsum_main : ∑ i ∈ Finset.range M,
      ∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i),
        (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) =
      ∫ u₁ in α..β₃,
        (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) := by
    unfold gridB3 gridA3; exact hsplit3.symm
  have hsum_err3 : ∑ _i ∈ Finset.range M, h₃ * ((1 / α) * ((3 / 2) * h₃ * B_strip + ε_uc / α)) =
      (β₃ - α) * ((1 / α) * ((3 / 2) * h₃ * B_strip + ε_uc / α)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    congr 1; dsimp [h₃]; field_simp [hM_pos.ne']
  rw [hsum_main, hsum_err3] at hsum_i
  exact hsum_i

/-- Given `0 < α`, `β ≤ 1 / 2`, `α < min β (1 / 3)`, and `0 < η_grid`, constructs `δ > 0`
(`θ = 1 - δ`) and a uniform mesh `M ≥ 1` whose constant-sifting-level bin integrals approximate
`u_f (1 / α) - I_T2(β) - I_T3(α, min β (1 / 3))` from above within `η_grid`. -/
theorem exists_grid_approx_T1_T2_T3 {α β η_grid : ℝ}
    (hα : 0 < α) (hβ : β ≤ 1 / 2) (hαβ : α < min β (1 / 3)) (hη : 0 < η_grid) :
    let β₃ := min β (1 / 3)
    let I_target := u_f (1 / α) -
      (∫ u₁ in β..(1 / 2 : ℝ), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁))) -
      (∫ u₁ in α..β₃,
        (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)))
    ∃ (δ : ℝ) (M : ℕ),
      0 < δ ∧ δ ≤ min (α / 8) (1 / 64) ∧
      1 ≤ M ∧ 1 / (M : ℝ) ≤ 1 / 64 ∧
      (β < 1 / 2 → ∀ j < M,
        0 < gridT2 β M j ∧ gridT2 β M j < gridT2 β M (j + 1) ∧
        β ≤ gridT2 β M j ∧ gridT2 β M (j + 1) ≤ 1 / 2 ∧
        min β (7 / 16) ≤ gridZ2 β δ M j ∧ gridZ2 β δ M j ≤ gridT2 β M j ∧
        gridZ2 β δ M j + δ ≤ (1 - δ) - gridT2 β M (j + 1)) ∧
      (∀ i < M, ∀ j < M,
        0 < gridA3 α β₃ M i ∧ gridA3 α β₃ M i < gridB3 α β₃ M i ∧
        α ≤ gridA3 α β₃ M i ∧ gridB3 α β₃ M i ≤ β₃ ∧
        0 < gridC3 α β₃ M i j ∧ gridC3 α β₃ M i j < gridD3 α β₃ M i j ∧
        gridA3 α β₃ M i ≤ gridC3 α β₃ M i j ∧ gridD3 α β₃ M i j ≤ (1 - gridA3 α β₃ M i) / 2 ∧
        min α (1 / 4) ≤ gridZ3 α β₃ δ M i j ∧ gridZ3 α β₃ δ M i j ≤ gridC3 α β₃ M i j ∧
        gridZ3 α β₃ δ M i j + δ ≤ (1 - δ) - gridB3 α β₃ M i - gridD3 α β₃ M i j) ∧
      I_target - η_grid ≤
        u_f ((1 - δ) / α) / (1 - δ) -
        (if β < 1 / 2 then
           ∑ j ∈ Finset.range M,
             ∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)),
               (1 / u₁) * (u_F (((1 - δ) - u₁) / gridZ2 β δ M j) / ((1 - δ) - u₁))
         else 0) -
        (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
           ∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
             ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
               (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂))) := by
  intro β₃ I_target
  have hβ_pos : 0 < β := lt_of_lt_of_le hα (hαβ.le.trans (min_le_left _ _))
  have hβ₃_le : β₃ ≤ 1 / 3 := min_le_right _ _
  have hc_T1 : ContinuousAt (fun x : ℝ => u_f (x / α) / x) 1 := by
    have hco : ContinuousOn (fun x : ℝ => u_f (x / α) / x) (Set.Ioi 0) :=
      (u_f_continuousOn.comp (continuousOn_id.div_const α) fun x hx => div_pos hx hα).div
        continuousOn_id fun x hx => ne_of_gt hx
    exact hco.continuousAt (Ioi_mem_nhds zero_lt_one)
  rw [Metric.continuousAt_iff] at hc_T1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hc_T1 (η_grid / 3) (by positivity)
  let K_vw : Set (ℝ × ℝ) := Set.Icc α (1 / 2) ×ˢ Set.Icc (1 / 4) 1
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ => u_F (p.2 / p.1) / p.2) K_vw := by
    refine ContinuousOn.div (u_F_continuousOn.comp (continuousOn_snd.div continuousOn_fst ?_) ?_)
      continuousOn_snd ?_
    · intro p hp; change p.1 ≠ 0; linarith [hp.1.1]
    · intro p hp; change 0 < p.2 / p.1; exact div_pos (by linarith [hp.2.1]) (by linarith [hp.1.1])
    · intro p hp; change p.2 ≠ 0; linarith [hp.2.1]
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK_cont
  set L_scale : ℝ := (1 / α) * (1 + 1 / α)
  have hL_pos : 0 < L_scale := by dsimp [L_scale]; positivity
  set ε_uc : ℝ := η_grid / (6 * L_scale)
  have hε_uc : 0 < ε_uc := by dsimp [ε_uc]; positivity
  obtain ⟨δ_uc, hδuc_pos, hδuc⟩ := Metric.uniformContinuousOn_iff.mp huc ε_uc hε_uc
  set δ : ℝ := min (min (α / 8) (1 / 64)) (min (δ₁ / 2) (δ_uc / 3))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  have hδ_top : δ ≤ min (α / 8) (1 / 64) := min_le_left _ _
  have hδ_64 : δ ≤ 1 / 64 := hδ_top.trans (min_le_right _ _)
  have hδ_1 : δ < δ₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδ_uc3 : δ ≤ δ_uc / 3 := (min_le_right _ _).trans (min_le_right _ _)
  set B_strip : ℝ := 1 / (α * min α (1 / 4))
  set M_strip : ℕ := Nat.ceil (9 * ((β₃ - α) / α) * B_strip * (β₃ - α) / η_grid) + 1
  set M_uc : ℕ := Nat.ceil (3 / δ_uc) + 1
  set M : ℕ := max 64 (max M_strip M_uc)
  have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 64) (le_max_left _ _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM64 : 1 / (M : ℝ) ≤ 1 / 64 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_max_left 64 _ : 64 ≤ M))
  have hMuc : 1 / (M : ℝ) < δ_uc / 3 := by
    have h1 : (3 / δ_uc) < (M : ℝ) := by
      have hle : M_uc ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have hc : 3 / δ_uc ≤ (Nat.ceil (3 / δ_uc) : ℝ) := Nat.le_ceil _
      have hm : (Nat.ceil (3 / δ_uc) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hle
      linarith
    rw [div_lt_iff₀ hM_pos]
    have hmul := (div_lt_iff₀ hδuc_pos).mp h1
    linarith
  refine ⟨δ, M, hδ_pos, hδ_top, hM1, hM64,
    fun hβ_lt => grid_props_T2 hβ_pos hβ_lt hδ_64 hM1,
    grid_props_T3 hα hαβ hβ₃_le hδ_64 hM1 hM64, ?_⟩
  have herr_T1 : u_f (1 / α) - η_grid / 3 ≤ u_f ((1 - δ) / α) / (1 - δ) := by
    have hd := hδ₁ (x := 1 - δ) (by
      rw [Real.dist_eq, show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]; exact hδ_1)
    rw [Real.dist_eq, div_one, abs_lt] at hd
    linarith [hd.1]
  have herr_T2_raw := grid_T2_approx_le hα hβ_pos (hαβ.le.trans (min_le_left _ _)) hβ
    hδ_pos hδ_64 hδ_uc3 hM1 hM64 hMuc hε_uc hδuc_pos hδuc
  have herr_T2_bd : (1 / 2 - β) * (ε_uc / α) ≤ η_grid / 3 := by
    have h1 : (1 / 2 - β) * (ε_uc / α) ≤ 1 * (ε_uc * L_scale) := by
      refine mul_le_mul (by linarith) ?_ (by positivity) zero_le_one
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ hε_uc.le
      dsimp [L_scale]; have : 0 < 1 / α := one_div_pos.mpr hα; nlinarith
    have h2 : 1 * (ε_uc * L_scale) = η_grid / 6 := by dsimp [ε_uc]; field_simp [hL_pos.ne']
    linarith
  have herr_T3_raw := grid_T3_approx_le hα hαβ hβ₃_le hδ_pos hδ_64 hδ_uc3
    hM1 hM64 hMuc hε_uc hδuc_pos (B_strip := B_strip) rfl hδuc
  have herr3_p1 : (β₃ - α) * ((1 / α) * ((3 / 2) * ((β₃ - α) / (M : ℝ)) * B_strip)) ≤ η_grid / 6 := by
    have hBs_pos : 0 < B_strip := by dsimp [B_strip]; positivity
    have hM_ge : 9 * ((β₃ - α) / α) * B_strip * (β₃ - α) / η_grid < (M : ℝ) := by
      have hle : M_strip ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hc := Nat.le_ceil (9 * ((β₃ - α) / α) * B_strip * (β₃ - α) / η_grid)
      have hm : (Nat.ceil (9 * ((β₃ - α) / α) * B_strip * (β₃ - α) / η_grid) : ℝ) + 1 ≤ (M : ℝ) := by
        exact_mod_cast hle
      linarith
    have hmul := (div_lt_iff₀ hη).mp hM_ge
    rw [show (β₃ - α) * (1 / α * (3 / 2 * ((β₃ - α) / (M : ℝ)) * B_strip)) =
      (9 * ((β₃ - α) / α) * B_strip * (β₃ - α)) / (6 * (M : ℝ)) by field_simp [hα.ne', hM_pos.ne']; ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have herr3_p2 : (β₃ - α) * ((1 / α) * (ε_uc / α)) ≤ η_grid / 6 := by
    have h1 : (β₃ - α) * ((1 / α) * (ε_uc / α)) ≤ 1 * (ε_uc * L_scale) := by
      refine mul_le_mul (by linarith) ?_ (by positivity) zero_le_one
      rw [show (1 / α) * (ε_uc / α) = ε_uc * ((1 / α) * (1 / α)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hε_uc.le
      dsimp [L_scale]; have : 0 < 1 / α := one_div_pos.mpr hα; nlinarith
    have h2 : 1 * (ε_uc * L_scale) = η_grid / 6 := by dsimp [ε_uc]; field_simp [hL_pos.ne']
    linarith
  dsimp only [I_target]
  linarith

/-! ### Section 3: Generalized Prime Number Theorem and Euler Product Asymptotics -/

/-- Prime Number Theorem in ratio form `π(X) / (X / log X) → 1`. -/
theorem pnt_ratio_asymp {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      |((((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / ((X : ℝ) / Real.log (X : ℝ))) - 1| ≤ δ := by
  obtain ⟨C, hC, hBV⟩ := PrimeBV.pnt_li2_error 2 (by norm_num)
  rw [Filter.Eventually, Filter.mem_atTop_sets] at hBV
  rcases hBV with ⟨R₀, hR₀⟩
  obtain ⟨N₁, hN₁4, hN₁⟩ := SieveDirect.li2_ratio_asymp (half_pos hδ)
  set X_log : ℕ := max 4 (Nat.ceil (Real.exp (2 * C / δ + 1)))
  set X₀ : ℕ := max N₁ (max X_log (Nat.ceil (max R₀ 4)))
  refine ⟨X₀, le_trans hN₁4 (le_max_left _ _), fun X hX => ?_⟩
  have hX4 : 4 ≤ X := hN₁4.trans ((le_max_left _ _).trans hX)
  have hXR : R₀ ≤ (X : ℝ) := (le_max_left R₀ 4).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hX))
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsc : 0 < (X : ℝ) / Real.log (X : ℝ) := div_pos hX_pos hlogX
  have hpnt : |(((Finset.Icc 1 ⌊(X : ℝ)⌋₊).filter Nat.Prime).card : ℝ) - li2 (X : ℝ)| ≤
      C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-2 : ℝ) := hR₀ (X : ℝ) hXR
  rw [Nat.floor_natCast] at hpnt
  have hpnt_div : |((((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) - li2 (X : ℝ)) /
      ((X : ℝ) / Real.log (X : ℝ))| ≤ δ / 2 := by
    rw [abs_div, abs_of_pos hsc, div_le_iff₀ hsc]
    have hlog_ge : 2 * C / δ + 1 ≤ Real.log (X : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by
          exact_mod_cast (le_max_right 4 _).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hX))))
    have hrpow : (Real.log (X : ℝ)) ^ (-2 : ℝ) = ((Real.log (X : ℝ)) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogX.le, Real.rpow_natCast]
    rw [hrpow] at hpnt
    have h1 : C * (X : ℝ) * ((Real.log (X : ℝ)) ^ 2)⁻¹ ≤ (δ / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by
      rw [show C * (X : ℝ) * ((Real.log (X : ℝ)) ^ 2)⁻¹ = (X : ℝ) / Real.log (X : ℝ) * (C / Real.log (X : ℝ)) by
        field_simp [hlogX.ne'], mul_comm (δ / 2)]
      refine mul_le_mul_of_nonneg_left ?_ hsc.le
      rw [div_le_iff₀ hlogX]
      have : (2 * C / δ) * (δ / 2) = C := by field_simp [hδ.ne']
      nlinarith
    exact hpnt.trans h1
  have hli := hN₁ X ((le_max_left _ _).trans hX)
  have hsplit : ((((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / ((X : ℝ) / Real.log (X : ℝ))) - 1 =
      (((((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) - li2 (X : ℝ)) / ((X : ℝ) / Real.log (X : ℝ))) +
      (li2 (X : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) - 1) := by
    field_simp [hsc.ne']; ring
  rw [hsplit]
  linarith [abs_add_le
    (((((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) - li2 (X : ℝ)) / ((X : ℝ) / Real.log (X : ℝ)))
    (li2 (X : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) - 1)]

private lemma card_primeFactors_ge_z_le {X M_mod : ℕ} {α z : ℝ}
    (hX : 2 ≤ X) (hM1 : 1 ≤ M_mod) (hMX2 : (M_mod : ℝ) ≤ (X : ℝ) ^ (2 : ℝ))
    (hα : 0 < α) (hz : (X : ℝ) ^ α ≤ z) :
    ((M_mod.primeFactors).filter (fun p : ℕ => z ≤ (p : ℝ))).card ≤ Nat.floor (2 / α) := by
  set S : Finset ℕ := (M_mod.primeFactors).filter (fun p : ℕ => z ≤ (p : ℝ))
  have hdvd : (∏ p ∈ S, p) ∣ M_mod :=
    (Finset.prod_dvd_prod_of_subset S M_mod.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd M_mod)
  have hprod_le : (∏ p ∈ S, (p : ℝ)) ≤ (M_mod : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (by omega) hdvd
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hz
  have hpow_le : z ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    calc z ^ S.card = ∏ _p ∈ S, z := (Finset.prod_const z).symm
      _ ≤ ∏ p ∈ S, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ => hz_pos.le) fun p hp => (Finset.mem_filter.mp hp).2
  have hXpow : (X : ℝ) ^ (α * (S.card : ℝ)) ≤ (X : ℝ) ^ (2 : ℝ) := by
    calc (X : ℝ) ^ (α * (S.card : ℝ)) = ((X : ℝ) ^ α) ^ (S.card : ℕ) := by
          rw [Real.rpow_mul hX_pos.le, Real.rpow_natCast]
      _ ≤ z ^ S.card := pow_le_pow_left₀ (Real.rpow_pos_of_pos hX_pos _).le hz S.card
      _ ≤ (X : ℝ) ^ (2 : ℝ) := hpow_le.trans (hprod_le.trans hMX2)
  have hexp_le : α * (S.card : ℝ) ≤ 2 := (Real.rpow_le_rpow_left_iff hX_gt1).mp hXpow
  exact Nat.le_floor ((le_div_iff₀ hα).mpr (by linarith))

/-- Uniform Euler-product asymptotic for `siftPrimes M_mod 1 z` valid for ANY `z_min > 0`
and any `1 ≤ M_mod ≤ X ^ 2` (removing the hardcoded `ChenCore.t0 / 2` restriction). -/
theorem eulerProd_siftPrimes_asymp_general {z_min ε : ℝ} (hz_min : 0 < z_min) (hε : 0 < ε) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X M_mod : ℕ, ∀ z : ℝ,
      X₀ ≤ X → 1 ≤ M_mod → (M_mod : ℝ) ≤ (X : ℝ) ^ (2 : ℝ) →
      (X : ℝ) ^ z_min ≤ z →
      |eulerProd chenG (siftPrimes M_mod 1 z) /
          (2 * singularFactor M_mod 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) - 1| ≤ ε := by
  set δ : ℝ := min (1 / 4) (ε / 10)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let g_tc : ℕ → ℝ := fun p => if 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hF1_lim : Tendsto
      (fun z : ℝ => (∏ p ∈ (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2)) / twinConst) atTop (𝓝 1) := by
    have hnat := ((Nat.Primes.hasProd_iff_hasProd_ite g_tc).mp multipliable_twinConst.hasProd).tendsto_prod_nat
    have hceil : Tendsto (fun z : ℝ => Nat.ceil z) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N => ⟨(N : ℝ), fun z hz => by exact_mod_cast hz.trans (Nat.le_ceil z)⟩
    have hcomp : Tendsto
        (fun z : ℝ => ∏ p ∈ (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p),
          (1 - 1 / ((p : ℝ) - 1) ^ 2)) atTop (𝓝 twinConst) := by
      refine (hnat.comp hceil).congr fun z => ?_
      dsimp only [Function.comp_apply, g_tc]
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases h1 : p.Prime <;> by_cases h2 : 2 < p <;> simp [h1, h2]
    have h := hcomp.div_const twinConst
    rwa [div_self twinConst_pos.ne'] at h
  have hF2_lim : Tendsto
      (fun z : ℝ => (Real.log z * ∏ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime,
        (1 - 1 / (p : ℝ))) / Real.exp (-Real.eulerMascheroniConstant)) atTop (𝓝 1) := by
    have h := mertens_third_asymptotic.div_const (Real.exp (-Real.eulerMascheroniConstant))
    rwa [div_self (Real.exp_pos _).ne'] at h
  rw [Metric.tendsto_atTop] at hF1_lim hF2_lim
  obtain ⟨Z₁, hZ₁⟩ := hF1_lim δ hδ
  obtain ⟨Z₂, hZ₂⟩ := hF2_lim δ hδ
  set K_pf : ℕ := Nat.floor (2 / z_min) + 1
  set Z₃ : ℝ := (K_pf : ℝ) / δ + 2
  set Z : ℝ := max 4 (max Z₁ (max Z₂ Z₃))
  have hZpos : 0 < Z := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set X₀ : ℕ := max 4 (Nat.ceil (Z ^ (z_min⁻¹)))
  refine ⟨X₀, le_max_left _ _, fun X M_mod z hX hM1 hMX2 hz_lo => ?_⟩
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  have hZ_le_z : Z ≤ z := by
    have hXge : Z ^ (z_min⁻¹) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hX)
    calc Z = (Z ^ (z_min⁻¹)) ^ z_min := by
          rw [← Real.rpow_mul hZpos.le, inv_mul_cancel₀ hz_min.ne', Real.rpow_one]
      _ ≤ (X : ℝ) ^ z_min := Real.rpow_le_rpow (Real.rpow_nonneg hZpos.le _) hXge hz_min.le
      _ ≤ z := hz_lo
  have hz4 : 4 ≤ z := (le_max_left _ _).trans hZ_le_z
  -- 3-factor decomposition of `eulerProd chenG (siftPrimes M_mod 1 z)`
  set Pgt2 : Finset ℕ := (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p)
  set Pall : Finset ℕ := (Finset.range (Nat.ceil z)).filter Nat.Prime
  set Dgt2 : Finset ℕ := (M_mod * 1).primeFactors.filter (2 < ·)
  set Dlt : Finset ℕ := Dgt2.filter (fun p => (p : ℝ) < z)
  set Dge : Finset ℕ := Dgt2.filter (fun p => z ≤ (p : ℝ))
  have hPall_eq : Pall = insert 2 Pgt2 := by
    ext p; simp only [Pall, Pgt2, Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
    exact ⟨fun ⟨hpz, hpp⟩ => (eq_or_lt_of_le hpp.two_le).elim (fun h => Or.inl h.symm) (fun hgt => Or.inr ⟨hpz, hpp, hgt⟩),
      by rintro (rfl | ⟨hpz, hpp, _⟩); exact ⟨Nat.lt_ceil.mpr (by exact_mod_cast (by linarith : (2 : ℝ) < z)), Nat.prime_two⟩; exact ⟨hpz, hpp⟩⟩
  have hPall_prod : ∏ p ∈ Pall, (1 - 1 / (p : ℝ)) = (1 / 2 : ℝ) * ∏ p ∈ Pgt2, (1 - 1 / (p : ℝ)) := by
    rw [hPall_eq, Finset.prod_insert (by simp [Pgt2])]; norm_num
  have hM_ne : M_mod * 1 ≠ 0 := by omega
  have hPgt2_split : Pgt2 = siftPrimes M_mod 1 z ∪ Dlt := by
    ext p; simp only [Pgt2, siftPrimes, Dlt, Dgt2, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpz, hpp, hp2⟩
      by_cases hdvd : p ∣ M_mod * 1
      · exact Or.inr ⟨⟨⟨hpp, hdvd, hM_ne⟩, hp2⟩, Nat.lt_ceil.mp hpz⟩
      · exact Or.inl ⟨hpz, hpp, hp2, hdvd⟩
    · rintro (⟨hpz, hpp, hp2, _⟩ | ⟨⟨⟨hpp, _, _⟩, hp2⟩, hpz⟩)
      · exact ⟨hpz, hpp, hp2⟩
      · exact ⟨Nat.lt_ceil.mpr hpz, hpp, hp2⟩
  have hPgt2_disj : Disjoint (siftPrimes M_mod 1 z) Dlt :=
    Finset.disjoint_left.mpr fun p hs hd =>
      (Finset.mem_filter.mp hs).2.2.2 (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).2.1
  have hDgt2_split : Dgt2 = Dlt ∪ Dge := by
    ext p; simp only [Dlt, Dge, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp => (lt_or_ge (p : ℝ) z).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩),
      by rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp⟩
  have hDgt2_disj : Disjoint Dlt Dge :=
    Finset.disjoint_left.mpr fun p h1 h2 => by linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hPgt2_prod : (∏ p ∈ siftPrimes M_mod 1 z, (1 - chenG p)) *
      (∏ p ∈ Dlt, (((p : ℝ) - 2) / ((p : ℝ) - 1))) =
      (∏ p ∈ Pgt2, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (∏ p ∈ Pgt2, (1 - 1 / (p : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    have h1 : ∏ p ∈ Pgt2, (1 - chenG p) = ∏ p ∈ Pgt2, ((1 - 1 / ((p : ℝ) - 1) ^ 2) * (1 - 1 / (p : ℝ))) :=
      Finset.prod_congr rfl fun p hp => by
        have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2
        have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
        simp only [chenG, hp2, ↓reduceIte]; field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]; ring
    rw [← h1, hPgt2_split, Finset.prod_union hPgt2_disj]; congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]; field_simp [(by linarith : (p : ℝ) - 1 ≠ 0)]; ring
  have hD_cancel : ∀ S : Finset ℕ, S ⊆ Dgt2 →
      (∏ p ∈ S, (((p : ℝ) - 2) / ((p : ℝ) - 1))) * (∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    intro S hS; rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun p hp => ?_
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hS hp)).2
    field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (p : ℝ) - 2 ≠ 0)]
  have hDlt_cancel := hD_cancel Dlt (Finset.filter_subset _ _)
  have hDge_cancel := hD_cancel Dge (Finset.filter_subset _ _)
  have hDlt_ne : (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hDlt_cancel; norm_num at hDlt_cancel
  have hDge_ne : (∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hDge_cancel; norm_num at hDge_cancel
  have hsf_eq : singularFactor M_mod 1 =
      twinConst * (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) * (∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    unfold singularFactor; change twinConst * ∏ p ∈ Dgt2, _ = _; rw [hDgt2_split, Finset.prod_union hDgt2_disj, mul_assoc]
  have hE_eq : eulerProd chenG (siftPrimes M_mod 1 z) =
      (∏ p ∈ Pgt2, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (2 * ∏ p ∈ Pall, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    unfold eulerProd
    have hmul : (∏ p ∈ siftPrimes M_mod 1 z, (1 - chenG p)) =
        ((∏ p ∈ Pgt2, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (∏ p ∈ Pgt2, (1 - 1 / (p : ℝ)))) *
          (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      calc ∏ p ∈ siftPrimes M_mod 1 z, (1 - chenG p)
          = (∏ p ∈ siftPrimes M_mod 1 z, (1 - chenG p)) *
              ((∏ p ∈ Dlt, (((p : ℝ) - 2) / ((p : ℝ) - 1))) * (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2)))) := by
                rw [hDlt_cancel, mul_one]
        _ = ((∏ p ∈ siftPrimes M_mod 1 z, (1 - chenG p)) * (∏ p ∈ Dlt, (((p : ℝ) - 2) / ((p : ℝ) - 1)))) *
              (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by ring
        _ = _ := by rw [hPgt2_prod]
    rw [hmul, hPall_prod]; ring
  have hrat_eq : eulerProd chenG (siftPrimes M_mod 1 z) /
      (2 * singularFactor M_mod 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) =
      ((∏ p ∈ Pgt2, (1 - 1 / ((p : ℝ) - 1) ^ 2)) / twinConst) *
      ((Real.log z * ∏ p ∈ Pall, (1 - 1 / (p : ℝ))) / Real.exp (-Real.eulerMascheroniConstant)) *
      (∏ p ∈ Dge, (((p : ℝ) - 2) / ((p : ℝ) - 1))) := by
    rw [hE_eq, hsf_eq, eq_inv_of_mul_eq_one_left hDge_cancel]
    field_simp [twinConst_pos.ne', (Real.exp_pos _).ne', (Real.log_pos (by linarith : 1 < z)).ne', hDlt_ne, hDge_ne]
  rw [hrat_eq]
  set F1 := (∏ p ∈ Pgt2, (1 - 1 / ((p : ℝ) - 1) ^ 2)) / twinConst
  set F2 := (Real.log z * ∏ p ∈ Pall, (1 - 1 / (p : ℝ))) / Real.exp (-Real.eulerMascheroniConstant)
  set F3 := ∏ p ∈ Dge, (((p : ℝ) - 2) / ((p : ℝ) - 1))
  have hF1 : |F1 - 1| ≤ δ := (Real.dist_eq _ _ ▸ hZ₁ z (((le_max_left _ _).trans (le_max_right _ _)).trans hZ_le_z)).le
  have hF2 : |F2 - 1| ≤ δ := (Real.dist_eq _ _ ▸ hZ₂ z ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hZ_le_z)).le
  have hF3_le1 : F3 ≤ 1 := by
    calc F3 ≤ ∏ _p ∈ Dge, (1 : ℝ) := Finset.prod_le_prod₀
          (fun p hp => by
            have hp2 : (2 : ℝ) < (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            exact div_nonneg (by linarith) (by linarith))
          (fun p hp => by
            have hp2 : (2 : ℝ) < (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            rw [div_le_one (by linarith)]
            linarith)
      _ = 1 := Finset.prod_const_one
  have hcard_le : Dge.card ≤ K_pf := by
    have hsub : Dge ⊆ M_mod.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ)) := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩
      dsimp only [Dgt2] at h1
      rw [mul_one] at h1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
    exact (Finset.card_le_card hsub).trans ((card_primeFactors_ge_z_le (by omega) hM1 hMX2 hz_min hz_lo).trans (Nat.le_succ _))
  have hbase_nn : 0 ≤ 1 - 1 / (z - 1) := by
    have : 1 / (z - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hbase_le1 : 1 - 1 / (z - 1) ≤ 1 := by
    have : 0 ≤ 1 / (z - 1) := one_div_nonneg.mpr (by linarith)
    linarith
  have hF3_ge : (1 - 1 / (z - 1)) ^ K_pf ≤ F3 := by
    calc (1 - 1 / (z - 1)) ^ K_pf
        ≤ (1 - 1 / (z - 1)) ^ Dge.card := pow_le_pow_of_le_one hbase_nn hbase_le1 hcard_le
      _ = ∏ _p ∈ Dge, (1 - 1 / (z - 1)) := (Finset.prod_const _).symm
      _ ≤ F3 := Finset.prod_le_prod₀ (fun _ _ => hbase_nn) fun p hp => by
          have hpz : z ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2
          rw [show ((p : ℝ) - 2) / ((p : ℝ) - 1) = 1 - 1 / ((p : ℝ) - 1) by field_simp [(by linarith : (p : ℝ) - 1 ≠ 0)]; ring]
          linarith [one_div_le_one_div_of_le (by linarith : 0 < z - 1) (by linarith : z - 1 ≤ (p : ℝ) - 1)]
  have hF3 : |F3 - 1| ≤ δ := by
    have hZ3_le : Z₃ ≤ z :=
      (le_max_right Z₂ Z₃).trans ((le_max_right Z₁ _).trans ((le_max_right 4 _).trans hZ_le_z))
    have hbern := one_add_mul_le_pow (a := -(1 / (z - 1))) (by linarith) K_pf
    have hbern' : 1 - (K_pf : ℝ) / (z - 1) ≤ (1 - 1 / (z - 1)) ^ K_pf := by
      have hl : 1 + (K_pf : ℝ) * (-(1 / (z - 1))) = 1 - (K_pf : ℝ) / (z - 1) := by ring
      have hr : 1 + -(1 / (z - 1)) = 1 - 1 / (z - 1) := by ring
      rwa [hl, hr] at hbern
    have hK_le : (K_pf : ℝ) / (z - 1) ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (K_pf : ℝ) / δ ≤ z - 1 := by dsimp [Z₃] at hZ3_le; linarith
      calc (K_pf : ℝ) = δ * ((K_pf : ℝ) / δ) := by field_simp [hδ.ne']
        _ ≤ δ * (z - 1) := mul_le_mul_of_nonneg_left h1 hδ.le
    rw [abs_le]; constructor <;> linarith
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : δ ≤ ε / 10 := min_le_right _ _
  have hF1b := abs_le.mp hF1; have hF2b := abs_le.mp hF2; have hF3b := abs_le.mp hF3
  have hF2_abs : |F2| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hF3_abs : |F3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ht1 : |(F1 - 1) * F2 * F3| ≤ (5 / 4) * δ := by
    rw [abs_mul, abs_mul]
    calc |F1 - 1| * |F2| * |F3| ≤ δ * (5 / 4) * 1 := by gcongr
      _ = (5 / 4) * δ := by ring
  have ht2 : |(F2 - 1) * F3| ≤ δ := by
    rw [abs_mul]
    calc |F2 - 1| * |F3| ≤ δ * 1 := by gcongr
      _ = δ := mul_one _
  rw [show F1 * F2 * F3 - 1 = (F1 - 1) * F2 * F3 + (F2 - 1) * F3 + (F3 - 1) by ring]
  linarith [abs_add_le ((F1 - 1) * F2 * F3 + (F2 - 1) * F3) (F3 - 1),
    abs_add_le ((F1 - 1) * F2 * F3) ((F2 - 1) * F3)]

/-! ### Section 4: Unified Shifted-Prime Sieve Engine, BJS Sublattice Bounds, and EH Remainder -/

noncomputable def piCount (X : ℕ) : ℝ :=
  (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ)

noncomputable def primeModCount (X k c : ℕ) : ℝ :=
  (((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % k = c % k)).card : ℝ)

noncomputable def ehError (X : ℕ) (a_fn : ℕ → ℕ) (k : ℕ) : ℝ :=
  |primeModCount X k (a_fn k) - piCount X / (Nat.totient k : ℝ)|

lemma ehError_nonneg (X : ℕ) (a_fn : ℕ → ℕ) (k : ℕ) : 0 ≤ ehError X a_fn k :=
  abs_nonneg _

private lemma ehError_le_pointwise {X k : ℕ} (hX : 4 ≤ X) (hk1 : 1 ≤ k) (hkX : k ≤ X)
    (a_fn : ℕ → ℕ) :
    ehError X a_fn k ≤ 4 * (X : ℝ) * (1 + Real.log (X : ℝ)) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hkX_R : (k : ℝ) ≤ (X : ℝ) := by exact_mod_cast hkX
  -- Bound `primeModCount X k (a_fn k) ≤ 2 * X / k`
  have hsub : (Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % k = a_fn k % k) ⊆
      (Finset.range (X + 1)).filter (fun m => (m ≡ a_fn k % k [MOD k]) ∧ 1 ^ 2 ∣ m) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, _, hmod⟩
    have hpX : p ≤ X := (Finset.mem_Icc.mp hI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, one_dvd p⟩
    change p % k = (a_fn k % k) % k
    rw [Nat.mod_mod]
    exact hmod
  have hcard_nat : ((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % k = a_fn k % k)).card ≤ X / k + 1 := by
    have h1 := (Finset.card_le_card hsub).trans
      (ExceptionalModuli.square_hits_le X k (a_fn k % k) 1 (Nat.coprime_one_right k))
    simpa using h1
  have hpmc_le : primeModCount X k (a_fn k) ≤ 2 * (X : ℝ) / (k : ℝ) := by
    unfold primeModCount
    have h1 : (((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % k = a_fn k % k)).card : ℝ) ≤
        ((X / k : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
    have h2 : ((X / k : ℕ) : ℝ) ≤ (X : ℝ) / (k : ℝ) := Nat.cast_div_le
    have h3 : (1 : ℝ) ≤ (X : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr hkX_R
    have h4 : (X : ℝ) / (k : ℝ) + (X : ℝ) / (k : ℝ) = 2 * (X : ℝ) / (k : ℝ) := by ring
    linarith
  -- Bound `piCount X / k.totient ≤ 2 * X * (1 + log X) / k`
  have hpi_le : piCount X ≤ (X : ℝ) := by
    unfold piCount
    have hcard : ((Finset.Icc 1 X).filter Nat.Prime).card ≤ X := by
      calc ((Finset.Icc 1 X).filter Nat.Prime).card ≤ (Finset.Icc 1 X).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = X := by simp
    exact_mod_cast hcard
  have htot_pos : (0 : ℝ) < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk1
  have htot_bd : piCount X / (k.totient : ℝ) ≤ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) / (k : ℝ) := by
    have hdiv_tot := ExceptionalModuli.div_totient_le_two_mul_one_add_log k hk1
    have hlog_le : Real.log (k : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hk_pos hkX_R
    calc piCount X / (k.totient : ℝ)
        ≤ (X : ℝ) / (k.totient : ℝ) := div_le_div_of_nonneg_right hpi_le htot_pos.le
      _ = ((X : ℝ) / (k : ℝ)) * ((k : ℝ) / (k.totient : ℝ)) := by field_simp [hk_pos.ne', htot_pos.ne']
      _ ≤ ((X : ℝ) / (k : ℝ)) * (2 * (1 + Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left (hdiv_tot.trans (by linarith)) (by positivity)
      _ = 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) / (k : ℝ) := by ring
  have hpmc_nn : 0 ≤ primeModCount X k (a_fn k) := Nat.cast_nonneg _
  have hpi_nn : 0 ≤ piCount X / (k.totient : ℝ) := div_nonneg (Nat.cast_nonneg _) htot_pos.le
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hpmc_le2 : primeModCount X k (a_fn k) ≤ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) / (k : ℝ) := by
    have hmul : 2 * (X : ℝ) ≤ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) := by nlinarith
    exact hpmc_le.trans (div_le_div_of_nonneg_right hmul hk_pos.le)
  unfold ehError
  rw [abs_le]
  have htwo_add : 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) / (k : ℝ) +
      2 * (X : ℝ) * (1 + Real.log (X : ℝ)) / (k : ℝ) =
      4 * (X : ℝ) * (1 + Real.log (X : ℝ)) / (k : ℝ) := by ring
  exact ⟨by linarith, by linarith⟩

/-- Cauchy–Schwarz `τ(k)^2`-weighted Elliott–Halberstam bound. -/
theorem eh_tau_sq_sum_bound (hEH : StandardElliottHalberstam) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C_rem : ℝ, 0 < C_rem ∧ ∀ X : ℕ, 4 ≤ X → ∀ a_fn : ℕ → ℕ,
      (∀ d : ℕ, 1 ≤ d → Nat.Coprime (a_fn d) d) →
      ∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 2) * ehError X a_fn k ≤
        C_rem * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 := by
  obtain ⟨C₁, hC₁, hEH_raw⟩ := hEH θ 25 hθ0 hθ1 (by norm_num)
  set C₂ : ℝ := C₁ * (4 * (2 : ℝ) ^ 17)
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨Real.sqrt C₂, Real.sqrt_pos.mpr hC₂, fun X hX4 a_fn ha_cop => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog2_gt : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have he4 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h4X : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) (he4.trans h4X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le zero_lt_one hlog2_gt
  set Q : ℕ := ⌊(X : ℝ) ^ θ⌋₊
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hX1 hθ0.le)
  have hQleX_R : (Q : ℝ) ≤ (X : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hX1 hθ1.le)
  have hQleX : Q ≤ X := by exact_mod_cast hQleX_R
  have hcs :
      (∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 2) * ehError X a_fn k) ^ 2 ≤
      (∑ k ∈ Finset.Icc 1 Q, ehError X a_fn k) *
      (∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 4) * ehError X a_fn k) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q)
      (fun k => Real.sqrt (ehError X a_fn k))
      (fun k => ((k.divisors.card : ℝ) ^ 2) * Real.sqrt (ehError X a_fn k))
    have h1 : ∑ k ∈ Finset.Icc 1 Q,
        Real.sqrt (ehError X a_fn k) * (((k.divisors.card : ℝ) ^ 2) * Real.sqrt (ehError X a_fn k)) =
        ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 2) * ehError X a_fn k :=
      Finset.sum_congr rfl fun k _ => by
        have hsq := Real.mul_self_sqrt (ehError_nonneg X a_fn k)
        calc Real.sqrt (ehError X a_fn k) * (((k.divisors.card : ℝ) ^ 2) * Real.sqrt (ehError X a_fn k))
            = ((k.divisors.card : ℝ) ^ 2) * (Real.sqrt (ehError X a_fn k) * Real.sqrt (ehError X a_fn k)) := by ring
          _ = ((k.divisors.card : ℝ) ^ 2) * ehError X a_fn k := by rw [hsq]
    have h2 : ∑ k ∈ Finset.Icc 1 Q, Real.sqrt (ehError X a_fn k) ^ 2 =
        ∑ k ∈ Finset.Icc 1 Q, ehError X a_fn k :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (ehError_nonneg X a_fn k)
    have h3 : ∑ k ∈ Finset.Icc 1 Q, (((k.divisors.card : ℝ) ^ 2) * Real.sqrt (ehError X a_fn k)) ^ 2 =
        ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 4) * ehError X a_fn k :=
      Finset.sum_congr rfl fun k _ => by
        rw [mul_pow, Real.sq_sqrt (ehError_nonneg X a_fn k), ← pow_mul]
    rwa [h1, h2, h3] at h
  have hfirst : ∑ k ∈ Finset.Icc 1 Q, ehError X a_fn k ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 25 := by
    have hraw := hEH_raw X (by omega) a_fn ha_cop
    have hrpow : (Real.log (X : ℝ)) ^ (25 : ℝ) = (Real.log (X : ℝ)) ^ (25 : ℕ) := by norm_cast
    rw [hrpow] at hraw
    exact hraw
  have hsecond : ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 4) * ehError X a_fn k ≤
      4 * (2 : ℝ) ^ 17 * (X : ℝ) * (Real.log (X : ℝ)) ^ 17 := by
    have h1 : ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 4) * ehError X a_fn k ≤
        (4 * (X : ℝ) * (1 + Real.log (X : ℝ))) * ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 4) / (k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkQ⟩
      have hpt := ehError_le_pointwise hX4 hk1 (hkQ.trans hQleX) a_fn
      calc ((k.divisors.card : ℝ) ^ 4) * ehError X a_fn k
          ≤ ((k.divisors.card : ℝ) ^ 4) * (4 * (X : ℝ) * (1 + Real.log (X : ℝ)) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hpt (by positivity)
        _ = 4 * (X : ℝ) * (1 + Real.log (X : ℝ)) * (((k.divisors.card : ℝ) ^ 4) / (k : ℝ)) := by ring
    have h2 : ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 4) / (k : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 16 := by
      have hdiv := ExceptionalModuli.sum_divisors_pow_div_le 4 Q hQ1
      have hlogQ : 1 + Real.log (Q : ℝ) ≤ 2 * Real.log (X : ℝ) := by
        have hl := Real.log_le_log (by exact_mod_cast hQ1) hQleX_R
        linarith
      have hnn : 0 ≤ 1 + Real.log (Q : ℝ) := by
        have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        linarith [Real.log_nonneg this]
      exact hdiv.trans (pow_le_pow_left₀ hnn hlogQ 16)
    calc ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 4) * ehError X a_fn k
        ≤ (4 * (X : ℝ) * (1 + Real.log (X : ℝ))) * (2 * Real.log (X : ℝ)) ^ 16 :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ (4 * (X : ℝ) * (2 * Real.log (X : ℝ))) * (2 * Real.log (X : ℝ)) ^ 16 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      _ = 4 * (2 : ℝ) ^ 17 * (X : ℝ) * (Real.log (X : ℝ)) ^ 17 := by ring
  have hsq_le :
      (∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 2) * ehError X a_fn k) ^ 2 ≤
      (Real.sqrt C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) ^ 2 := by
    have hf_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 Q, ehError X a_fn k := Finset.sum_nonneg fun k _ => ehError_nonneg X a_fn k
    have hs_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 4) * ehError X a_fn k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (ehError_nonneg X a_fn k)
    calc (∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 2) * ehError X a_fn k) ^ 2
        ≤ (C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 25) * (4 * (2 : ℝ) ^ 17 * (X : ℝ) * (Real.log (X : ℝ)) ^ 17) :=
          hcs.trans (mul_le_mul hfirst hsecond hs_nn (by positivity))
      _ = C₂ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 8 := by
          dsimp [C₂]; field_simp [hlogX_pos.ne']
      _ = (Real.sqrt C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hC₂.le, ← pow_mul]
  have hrhs_nn : 0 ≤ Real.sqrt C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 := by positivity
  nlinarith [sq_nonneg ((∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 2) * ehError X a_fn k) -
    Real.sqrt C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)]

private lemma sum_tau_sq_B_err_le {X : ℕ} {θ B_err : ℝ}
    (hX4 : 4 ≤ X) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB_nn : 0 ≤ B_err) :
    ∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 2) * B_err ≤
      B_err * (X : ℝ) ^ θ * (2 * Real.log (X : ℝ)) ^ 4 := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog2_gt : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have he4 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h4X : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (he4.trans h4X))
  set Q : ℕ := ⌊(X : ℝ) ^ θ⌋₊
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hX1 hθ0.le)
  have hQ_rpow : (Q : ℝ) ≤ (X : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hQleX_R : (Q : ℝ) ≤ (X : ℝ) := hQ_rpow.trans (Real.rpow_le_self_of_one_le hX1 hθ1.le)
  have h1 : ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 2) * B_err ≤
      B_err * (X : ℝ) ^ θ * ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 2) / (k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkQ⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk_le : (k : ℝ) ≤ (X : ℝ) ^ θ := (by exact_mod_cast hkQ : (k : ℝ) ≤ (Q : ℝ)).trans hQ_rpow
    have hrat : (1 : ℝ) ≤ (X : ℝ) ^ θ / (k : ℝ) := (one_le_div hk_pos).mpr hk_le
    have hmul := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ ((k.divisors.card : ℝ) ^ 2) * B_err)
    calc ((k.divisors.card : ℝ) ^ 2) * B_err
        ≤ (((k.divisors.card : ℝ) ^ 2) * B_err) * ((X : ℝ) ^ θ / (k : ℝ)) := by simpa using hmul
      _ = B_err * (X : ℝ) ^ θ * (((k.divisors.card : ℝ) ^ 2) / (k : ℝ)) := by ring
  have h2 : ∑ k ∈ Finset.Icc 1 Q, ((k.divisors.card : ℝ) ^ 2) / (k : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 4 := by
    have hdiv := ExceptionalModuli.sum_divisors_pow_div_le 2 Q hQ1
    have hlogQ : 1 + Real.log (Q : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hl := Real.log_le_log (by exact_mod_cast hQ1) hQleX_R
      linarith
    have hnn : 0 ≤ 1 + Real.log (Q : ℝ) := by
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      linarith [Real.log_nonneg this]
    exact hdiv.trans (pow_le_pow_left₀ hnn hlogQ 4)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma divisor_regroup_step (M j : ℕ) (A : Finset ℕ) (H : ℕ → ℝ)
    (hA : ∀ p ∈ A, 1 ≤ p) (hH : ∀ n, 0 ≤ H n) :
    ∑ p ∈ A, ∑ k ∈ Finset.Icc 1 (M / p), ((k.divisors.card : ℝ) ^ j) * H (p * k) ≤
      ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) ^ (j + 1)) * H n := by
  set S := A.sigma (fun p => Finset.Icc 1 (M / p))
  have hmaps : ∀ x ∈ S, x.1 * x.2 ∈ Finset.Icc 1 M := fun x hx => by
    rcases Finset.mem_sigma.mp hx with ⟨hp, hk⟩; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
    have hp1 := hA x.1 hp
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hp1 hk1, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp1).mp hkM⟩
  rw [Finset.sum_sigma', ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hfib : (S.filter (fun x => x.1 * x.2 = n)).card ≤ n.divisors.card :=
    Finset.card_le_card_of_injOn (fun x => x.1)
      (fun x hx => Nat.mem_divisors.mpr ⟨⟨x.2, (Finset.mem_filter.mp hx).2.symm⟩, by omega⟩)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        dsimp only at heq
        have hp1 : 0 < x₁.1 := hA x₁.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hx₁).1).1
        have hk : x₁.2 = x₂.2 :=
          Nat.eq_of_mul_eq_mul_left hp1 (by rw [(Finset.mem_filter.mp hx₁).2, ← (Finset.mem_filter.mp hx₂).2, heq])
        cases x₁; cases x₂; dsimp at heq hk; subst heq; subst hk; rfl)
  calc ∑ x ∈ S.filter (fun x => x.1 * x.2 = n), ((x.2.divisors.card : ℝ) ^ j) * H (x.1 * x.2)
      ≤ ∑ _x ∈ S.filter (fun x => x.1 * x.2 = n), ((n.divisors.card : ℝ) ^ j) * H n :=
        Finset.sum_le_sum fun x hx => by
          have heq := (Finset.mem_filter.mp hx).2; rw [heq]
          have htau : (x.2.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
            exact_mod_cast ExceptionalModuli.divisors_card_le_of_dvd ⟨x.1, by rw [mul_comm, heq]⟩ (by omega)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htau j) (hH n)
    _ = ((S.filter (fun x => x.1 * x.2 = n)).card : ℝ) * (((n.divisors.card : ℝ) ^ j) * H n) := by
        simp [nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * (((n.divisors.card : ℝ) ^ j) * H n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hfib) (mul_nonneg (by positivity) (hH n))
    _ = ((n.divisors.card : ℝ) ^ (j + 1)) * H n := by rw [pow_succ']; ring

/-- Unified shifted-prime sieve configuration covering both Goldbach (`N - p`)
and Shifted Twin Primes (`p + 2 * h`). -/
structure ShiftedPrimeSetup (X M_even : ℕ) where
  cand : Finset ℕ
  shift : ℕ → ℕ
  a_fn : ℕ → ℕ
  B_err : ℝ
  hEven : Even M_even
  hM2 : 2 ≤ M_even
  hMX : (M_even : ℝ) ≤ (X : ℝ)
  hshift_inj : Set.InjOn shift (cand : Set ℕ)
  hshift_bounds : ∀ p ∈ cand, 2 ≤ shift p ∧ shift p ≤ X ∧ Nat.Coprime (shift p) M_even
  ha_cop : ∀ k : ℕ, 1 ≤ k → Nat.Coprime (a_fn k) k
  hB_nn : 0 ≤ B_err
  hmass_approx : ∀ k : ℕ, 1 ≤ k → Nat.Coprime k M_even →
    |(((cand.image shift).filter (fun m => k ∣ m)).card : ℝ) - primeModCount X k (a_fn k)| ≤ B_err

private lemma prod_totient_of_prime_finset_eh {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).totient = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

private lemma gProd_chenG_eq_inv_totient_eh {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime ∧ 2 < p) :
    gProd chenG (∏ p ∈ R, p) = 1 / (((∏ p ∈ R, p).totient : ℕ) : ℝ) := by
  unfold gProd
  rw [SieveDirect.primeFactors_prod_of_prime_sd (fun p hp => (hR p hp).1),
    prod_totient_of_prime_finset_eh (fun p hp => (hR p hp).1), Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => by
    have hp2 := (hR p hp).2
    simp only [chenG, hp2, ↓reduceIte, one_div, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

private lemma prod_union_injOn_eh {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ((Q.powerset ×ˢ P'.powerset.filter W : Finset (Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ heq
  rcases Finset.mem_product.mp h₁ with ⟨hS₁, hT₁⟩; rcases Finset.mem_product.mp h₂ with ⟨hS₂, hT₂⟩
  have hS₁Q := Finset.mem_powerset.mp hS₁; have hS₂Q := Finset.mem_powerset.mp hS₂
  have hT₁P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
  have hT₂P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
  have hun : S₁ ∪ T₁ = S₂ ∪ T₂ := by
    rw [← SieveDirect.primeFactors_prod_of_prime_sd (fun p hp => hprime p (Finset.union_subset_union hS₁Q hT₁P hp)),
      ← SieveDirect.primeFactors_prod_of_prime_sd (fun p hp => hprime p (Finset.union_subset_union hS₂Q hT₂P hp))]
    exact congrArg Nat.primeFactors heq
  have hS : S₁ = S₂ := by
    ext p; constructor <;> intro hp
    · rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_left T₁ hp) with h | h
      · exact h
      · exact absurd (hT₂P h) (Finset.disjoint_left.mp hdisj (hS₁Q hp))
    · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_left T₂ hp) with h | h
      · exact h
      · exact absurd (hT₁P h) (Finset.disjoint_left.mp hdisj (hS₂Q hp))
  have hT : T₁ = T₂ := by
    ext p; constructor <;> intro hp
    · rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_right S₁ hp) with h | h
      · exact absurd (hT₁P hp) (Finset.disjoint_left.mp hdisj (hS₂Q h))
      · exact h
    · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_right S₂ hp) with h | h
      · exact absurd (hT₂P hp) (Finset.disjoint_left.mp hdisj (hS₁Q h))
      · exact h
  rw [hS, hT]

private lemma riRemX_le_eh_sum {X M_even M_mod e : ℕ} (S : ShiftedPrimeSetup X M_even)
    {u₀ z θ D_sieve : ℝ} {Q P' : Finset ℕ}
    (hdisj : Disjoint Q P') (hQP : Q ∪ P' = siftPrimes M_mod 1 z)
    (hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀)
    (hM_dvd : M_even ∣ M_mod) (he1 : 1 ≤ e) (he_cop : Nat.Coprime e M_even)
    (he_sift : ∀ p ∈ siftPrimes M_mod 1 z, ¬ p ∣ e)
    (hD_eq : D_sieve = (X : ℝ) ^ θ / ((e : ℝ) * SieveDirect.prodSmallPrimes u₀))
    (W : Finset ℕ → Prop) [DecidablePred W]
    (hW_bound : ∀ S₁ ∈ Q.powerset, ∀ T₁ ∈ P'.powerset.filter W,
      ((∏ p ∈ S₁ ∪ T₁, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve) :
    SieveDirect.riRemX ((S.cand.image S.shift).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ)) (gProd chenG)
      (piCount X / (e.totient : ℝ)) Q P' W ≤
    ∑ m_s ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / e), (ehError X S.a_fn (e * m_s) + S.B_err) := by
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_le : (∏ q ∈ Q, (q : ℝ)) ≤ SieveDirect.prodSmallPrimes u₀ :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hQ_sub
      (fun q hq => by exact_mod_cast (Finset.mem_filter.mp (hQ_sub hq)).2.1.pos.le)
      (fun q hq _ => by exact_mod_cast (Finset.mem_filter.mp hq).2.1.one_le)
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
  have hD_nn : 0 ≤ D_sieve := by rw [hD_eq]; have := SieveDirect.prodSmallPrimes_pos u₀; positivity
  set dom := Q.powerset ×ˢ P'.powerset.filter W
  set F : ℕ → ℝ := fun m_s => ehError X S.a_fn (e * m_s) + S.B_err
  rw [SieveDirect.riRemX, ← Finset.sum_product']
  have hle_F : ∑ ST ∈ dom,
      |sieveDivMass ((S.cand.image S.shift).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
          (∏ p ∈ ST.1 ∪ ST.2, p) -
        gProd chenG (∏ p ∈ ST.1 ∪ ST.2, p) * (piCount X / (e.totient : ℝ))| ≤
      ∑ ST ∈ dom, F (∏ p ∈ ST.1 ∪ ST.2, p) := Finset.sum_le_sum fun ST hST => by
    rcases Finset.mem_product.mp hST with ⟨hS₁, hT₁⟩
    set R := ST.1 ∪ ST.2
    have hR : ∀ p ∈ R, p.Prime ∧ 2 < p ∧ ¬ p ∣ M_even ∧ ¬ p ∣ e := fun p hp => by
      have hpS : p ∈ siftPrimes M_mod 1 z :=
        hQP ▸ Finset.union_subset_union (Finset.mem_powerset.mp hS₁)
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1) hp
      rcases Finset.mem_filter.mp hpS with ⟨_, hpP, hp2, hpnd⟩
      exact ⟨hpP, hp2, fun hd => hpnd (dvd_mul_of_dvd_left (dvd_trans hd hM_dvd) 1), he_sift p hpS⟩
    set m_s := ∏ p ∈ R, p
    have hms_pos : 1 ≤ m_s := Finset.prod_pos fun p hp => (hR p hp).1.pos
    have hcop_em : Nat.Coprime e m_s :=
      Nat.Coprime.prod_right fun p hp => ((hR p hp).1.coprime_iff_not_dvd.mpr (hR p hp).2.2.2).symm
    have hcop_mM : Nat.Coprime m_s M_even :=
      Nat.Coprime.prod_left fun p hp => (hR p hp).1.coprime_iff_not_dvd.mpr (hR p hp).2.2.1
    have hmain_eq : gProd chenG m_s * (piCount X / (e.totient : ℝ)) =
        piCount X / ((e * m_s).totient : ℝ) := by
      rw [gProd_chenG_eq_inv_totient_eh (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩),
        Nat.totient_mul hcop_em, Nat.cast_mul]; ring
    rw [hmain_eq, sieveDivMass_const_one]
    have hfilt : ((S.cand.image S.shift).filter (fun n => e ∣ n)).filter (fun n => m_s ∣ n) =
        (S.cand.image S.shift).filter (fun n => (e * m_s) ∣ n) := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hn, hen⟩, hmn⟩ => ⟨hn, hcop_em.mul_dvd_of_dvd_of_dvd hen hmn⟩,
        fun ⟨hn, h⟩ => ⟨⟨hn, dvd_trans (dvd_mul_right e m_s) h⟩, dvd_trans (dvd_mul_left m_s e) h⟩⟩
    rw [hfilt]
    have hm_approx := S.hmass_approx (e * m_s) (Nat.mul_pos he1 hms_pos) (he_cop.mul_left hcop_mM)
    dsimp only [F, ehError]
    have htri := abs_add_le
      ((((S.cand.image S.shift).filter (fun n => (e * m_s) ∣ n)).card : ℝ) - primeModCount X (e * m_s) (S.a_fn (e * m_s)))
      (primeModCount X (e * m_s) (S.a_fn (e * m_s)) - piCount X / ((e * m_s).totient : ℝ))
    rw [sub_add_sub_cancel] at htri
    linarith
  have hmaps : ∀ ST ∈ dom, (∏ p ∈ ST.1 ∪ ST.2, p) ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / e) := fun ST hST => by
    rcases Finset.mem_product.mp hST with ⟨hS₁, hT₁⟩
    have hm_pos : 1 ≤ ∏ p ∈ ST.1 ∪ ST.2, p := Finset.prod_pos fun p hp =>
      (hprime p (Finset.union_subset_union (Finset.mem_powerset.mp hS₁)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1) hp)).pos
    have hm_lt : ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (X : ℝ) ^ θ / (e : ℝ) :=
      calc ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve := hW_bound ST.1 hS₁ ST.2 hT₁
        _ ≤ SieveDirect.prodSmallPrimes u₀ * D_sieve := mul_le_mul_of_nonneg_right hQ_le hD_nn
        _ = (X : ℝ) ^ θ / (e : ℝ) := by
            rw [hD_eq]; field_simp [(SieveDirect.prodSmallPrimes_pos u₀).ne', hepos.ne']
    have hem_lt : ((e * ∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (X : ℝ) ^ θ := by
      rw [Nat.cast_mul, mul_comm]; exact (lt_div_iff₀ hepos).mp hm_lt
    exact Finset.mem_Icc.mpr ⟨hm_pos, (Nat.le_div_iff_mul_le he1).mpr
      (by simpa [mul_comm] using Nat.le_floor hem_lt.le)⟩
  refine hle_F.trans ?_
  rw [← Finset.sum_image (prod_union_injOn_eh hdisj hprime W)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
    fun _ _ _ => add_nonneg (ehError_nonneg _ _ _) S.hB_nn

private lemma singularFactor_mul_prime_le {M_even q : ℕ} {δ_S : ℝ}
    (hM_ne : M_even ≠ 0) (hqP : q.Prime) (hq2 : 2 < q) (hndvd : ¬ q ∣ M_even)
    (hδ : 0 < δ_S) (hq_big : 1 / δ_S + 2 ≤ (q : ℝ)) :
    |singularFactor (M_even * q) 1 / singularFactor M_even 1 - 1| ≤ δ_S := by
  have hpf_eq : ((M_even * q) * 1).primeFactors.filter (2 < ·) =
      insert q ((M_even * 1).primeFactors.filter (2 < ·)) := by
    rw [mul_one, mul_one, Nat.primeFactors_mul hM_ne hqP.ne_zero, hqP.primeFactors]
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨by rintro ⟨h | rfl, hp2⟩; exact Or.inr ⟨h, hp2⟩; exact Or.inl rfl,
      by rintro (rfl | ⟨h, hp2⟩); exact ⟨Or.inr rfl, hq2⟩; exact ⟨Or.inl h, hp2⟩⟩
  have hq_not : q ∉ (M_even * 1).primeFactors.filter (2 < ·) := by
    rw [mul_one]; simp only [Finset.mem_filter, Nat.mem_primeFactors, not_and]
    intro h _; exact absurd h.2.1 hndvd
  have hsf_mul : singularFactor (M_even * q) 1 = singularFactor M_even 1 * (((q : ℝ) - 1) / ((q : ℝ) - 2)) := by
    unfold singularFactor
    rw [hpf_eq, Finset.prod_insert hq_not]; ring
  have hsf_pos := singularFactor_pos M_even 1
  have hq2R : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
  rw [hsf_mul, mul_div_cancel_left₀ _ hsf_pos.ne',
    show ((q : ℝ) - 1) / ((q : ℝ) - 2) - 1 = 1 / ((q : ℝ) - 2) by
      field_simp [(by linarith : (q : ℝ) - 2 ≠ 0)]; ring,
    abs_of_pos (one_div_pos.mpr (by linarith)), div_le_iff₀ (by linarith)]
  have h1 : (1 / δ_S) * δ_S = 1 := by field_simp [hδ.ne']
  have h2 : 1 / δ_S ≤ (q : ℝ) - 2 := by linarith
  nlinarith

/-- Uniform BJS linear sieve upper bound on any sublattice `{m ∈ I : e ∣ m}` with constant sifting
exponent `z₀ ∈ [z_min, 1]` and gap `z₀ + δ_gap ≤ rem ≤ θ`. -/
theorem sublattice_bjs_upper {z_min z₀ θ δ_gap δ_k : ℝ}
    (hz_min : 0 < z_min) (hz₀_lo : z_min ≤ z₀) (_hz₀_hi : z₀ ≤ 1)
    (hθ_hi : θ ≤ 1) (hgap : 0 < δ_gap) (hδk : 0 < δ_k) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ (X M_even M_mod e : ℕ) (S : ShiftedPrimeSetup X M_even),
      X₀ ≤ X → 1 ≤ M_mod → M_even ∣ M_mod → (M_mod : ℝ) ≤ (X : ℝ) ^ (2 : ℝ) →
      |singularFactor M_mod 1 / singularFactor M_even 1 - 1| ≤ min (1 / 8) (δ_k * z_min / 64) →
      1 ≤ e → Nat.Coprime e M_even →
      (∀ p ∈ siftPrimes M_mod 1 ((X : ℝ) ^ z₀), ¬ p ∣ e) →
      z₀ + δ_gap ≤ θ - Real.log (e : ℝ) / Real.log (X : ℝ) →
      let rem := θ - Real.log (e : ℝ) / Real.log (X : ℝ)
      sieveCount ((S.cand.image S.shift).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
        (siftPrimes M_mod 1 ((X : ℝ) ^ z₀)) ≤
        (4 * u_F (rem / z₀) / rem + δ_k) *
          (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (1 / (e.totient : ℝ)) +
        ∑ m_s ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / e), (ehError X S.a_fn (e * m_s) + S.B_err) := by
  have hz₀_pos : 0 < z₀ := lt_of_lt_of_le hz_min hz₀_lo
  set B_k : ℝ := 4 / z_min
  have hBk_pos : 0 < B_k := div_pos (by norm_num) hz_min
  set ε : ℝ := min (1 / 74) (δ_k / (16 * B_k * (SieveDirect.bjsLyapBound + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  obtain ⟨u₀, _, hMert⟩ := chen_allLevelsMertensCond hε0
  have hkern_cont : ContinuousOn (fun r : ℝ => 4 * u_F (r / z₀) / r) (Set.Icc z₀ 1) := by
    refine ContinuousOn.div (continuousOn_const.mul
      (u_F_continuousOn.comp (continuousOn_id.div_const z₀) ?_)) continuousOn_id ?_
    · intro r hr; change 0 < r / z₀; exact div_pos (lt_of_lt_of_le hz₀_pos hr.1) hz₀_pos
    · intro r hr; change r ≠ 0; exact (lt_of_lt_of_le hz₀_pos hr.1).ne'
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hkern_cont
  obtain ⟨δ_uc, hδuc_pos, hδuc⟩ := Metric.uniformContinuousOn_iff.mp huc (δ_k / 3) (by positivity)
  set δ_LV : ℝ := min (1 / 8) (δ_k * z_min / 64)
  have hδLV : 0 < δ_LV := lt_min (by norm_num) (by positivity)
  obtain ⟨X_pnt, hXpnt4, hXpnt⟩ := pnt_ratio_asymp hδLV
  obtain ⟨X_V, _, hXV⟩ := eulerProd_siftPrimes_asymp_general hz_min hδLV
  set Δ_lim : ℝ := min (δ_gap / 2) (δ_uc / 2)
  have hΔlim : 0 < Δ_lim := lt_min (half_pos hgap) (half_pos hδuc_pos)
  set X_Q : ℕ := max 4 (Nat.ceil (Real.exp ((Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim)))
  refine ⟨max X_pnt (max X_V X_Q), le_trans hXpnt4 (le_max_left _ _),
    fun X M_even M_mod e S hX hMmod1 hMdvd hMX2 hSrat he1 hecop hesift hrem_lo => ?_⟩
  dsimp only
  set rem := θ - Real.log (e : ℝ) / Real.log (X : ℝ)
  have hX4 : 4 ≤ X := hXpnt4.trans ((le_max_left _ _).trans hX)
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hX1
  have hrem_hi : rem ≤ 1 := by
    have : 0 ≤ Real.log (e : ℝ) / Real.log (X : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast he1)) hlogX.le
    dsimp [rem]; linarith
  have hCQ_pos := SieveDirect.prodSmallPrimes_pos u₀
  set Δ_Q : ℝ := Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (X : ℝ)
  have hΔQ_nn : 0 ≤ Δ_Q := div_nonneg (Real.log_nonneg (SieveDirect.prodSmallPrimes_ge_one u₀)) hlogX.le
  have hΔQ_lt : Δ_Q < Δ_lim := by
    have hlog_ge : (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim ≤ Real.log (X : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by
          exact_mod_cast (le_max_right 4 _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hX))))
    dsimp [Δ_Q]; rw [div_lt_iff₀ hlogX]
    have h := mul_le_mul_of_nonneg_left hlog_ge hΔlim.le
    rw [mul_div_cancel₀ _ hΔlim.ne'] at h
    linarith
  have hΔQ_gap : Δ_Q < δ_gap / 2 := lt_of_lt_of_le hΔQ_lt (min_le_left _ _)
  have hΔQ_uc : Δ_Q < δ_uc := lt_of_lt_of_le hΔQ_lt ((min_le_right _ _).trans (by linarith))
  set z : ℝ := (X : ℝ) ^ z₀
  have hz1 : 1 < z := Real.one_lt_rpow hX1 hz₀_pos
  have hz_lo : (X : ℝ) ^ z_min ≤ z := Real.rpow_le_rpow_of_exponent_le hX1.le hz₀_lo
  set D_sieve : ℝ := (X : ℝ) ^ θ / ((e : ℝ) * SieveDirect.prodSmallPrimes u₀)
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
  have hD_pos : 0 < D_sieve := by dsimp [D_sieve]; positivity
  set rem_s : ℝ := rem - Δ_Q
  have hlogD : Real.log D_sieve = rem_s * Real.log (X : ℝ) := by
    dsimp [D_sieve, rem_s, rem, Δ_Q]
    rw [Real.log_div (Real.rpow_pos_of_pos hXpos θ).ne' (mul_pos he_pos hCQ_pos).ne',
      Real.log_rpow hXpos θ, Real.log_mul he_pos.ne' hCQ_pos.ne']
    field_simp [hlogX.ne']; ring
  have hlogz : Real.log z = z₀ * Real.log (X : ℝ) := Real.log_rpow hXpos z₀
  have hs_eq : Real.log D_sieve / Real.log z = rem_s / z₀ := by
    rw [hlogD, hlogz]; field_simp [hlogX.ne', hz₀_pos.ne']
  have hrems_ge : z₀ ≤ rem_s := by dsimp [rem_s]; linarith
  have hrems_le : rem_s ≤ 1 := by dsimp [rem_s]; linarith
  have hDz : z ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by linarith) hD_pos, hlogz, hlogD]
    exact mul_le_mul_of_nonneg_right hrems_ge hlogX.le
  set Q : Finset ℕ := (siftPrimes M_mod 1 z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (siftPrimes M_mod 1 z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' :=
    Finset.disjoint_left.mpr fun p h1 h2 => by linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hQP : Q ∪ P' = siftPrimes M_mod 1 z := by
    ext p; simp only [Q, P', Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
  have hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀ := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hs, hpu⟩; rcases Finset.mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ eulerProd chenG Q := Finset.prod_nonneg fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ chenG p ∧ chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  set I_e : Finset ℕ := (S.cand.image S.shift).filter (fun n => e ∣ n)
  set X_e : ℝ := piCount X / (e.totient : ℝ)
  have hX_nn : 0 ≤ X_e := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hub := SieveDirect.upper_explicit_with_X (I := I_e) hdisj (fun _ => (1 : ℝ)) chenG hX_nn
    hz1 hDz hε0 hε74 (fun _ _ => zero_le_one) hprime hQ_V hP'_lt hg (hMert M_mod 1 z)
  dsimp only at hub
  have hrem_bd := riRemX_le_eh_sum S hdisj hQP hQ_sub hMdvd he1 hecop hesift rfl (DPlus D_sieve)
    fun S₁ hS₁ T₁ hT₁ => (riRemPlus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz) hS₁ hT₁).2.2
  -- Ratio bounds on `P_rat * V_rat * S_rat`
  set P_rat : ℝ := piCount X / ((X : ℝ) / Real.log (X : ℝ))
  set V_base : ℝ := 2 * singularFactor M_mod 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  set V_rat : ℝ := eulerProd chenG (siftPrimes M_mod 1 z) / V_base
  set S_rat : ℝ := singularFactor M_mod 1 / singularFactor M_even 1
  have hVbase_pos : 0 < V_base :=
    div_pos (mul_pos (mul_pos (by norm_num) (singularFactor_pos M_mod 1)) (Real.exp_pos _)) (Real.log_pos hz1)
  have hsf_even_pos := singularFactor_pos M_even 1
  have hP_err : |P_rat - 1| ≤ δ_LV := hXpnt X ((le_max_left _ _).trans hX)
  have hV_err : |V_rat - 1| ≤ δ_LV :=
    hXV X M_mod z (((le_max_left _ _).trans (le_max_right _ _)).trans hX) hMmod1 hMX2 hz_lo
  have hS_err : |S_rat - 1| ≤ δ_LV := hSrat
  have h18 : δ_LV ≤ 1 / 8 := min_le_left _ _
  have hPb := abs_le.mp hP_err; have hVb := abs_le.mp hV_err; have hSb := abs_le.mp hS_err
  have hPVS_err : |P_rat * V_rat * S_rat - 1| ≤ 4 * δ_LV := by
    have hVabs : |V_rat| ≤ 9 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hSabs : |S_rat| ≤ 9 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht1 : |(P_rat - 1) * V_rat * S_rat| ≤ (81 / 64) * δ_LV := by
      rw [abs_mul, abs_mul]
      calc |P_rat - 1| * |V_rat| * |S_rat| ≤ δ_LV * (9 / 8) * (9 / 8) := by gcongr
        _ = (81 / 64) * δ_LV := by ring
    have ht2 : |(V_rat - 1) * S_rat| ≤ (9 / 8) * δ_LV := by
      rw [abs_mul]
      calc |V_rat - 1| * |S_rat| ≤ δ_LV * (9 / 8) := by gcongr
        _ = (9 / 8) * δ_LV := by ring
    rw [show P_rat * V_rat * S_rat - 1 = (P_rat - 1) * V_rat * S_rat + (V_rat - 1) * S_rat + (S_rat - 1) by ring]
    linarith [abs_add_le ((P_rat - 1) * V_rat * S_rat + (V_rat - 1) * S_rat) (S_rat - 1),
      abs_add_le ((P_rat - 1) * V_rat * S_rat) ((V_rat - 1) * S_rat)]
  have hPVS_nn : 0 ≤ P_rat * V_rat * S_rat := by linarith [(abs_le.mp hPVS_err).1]
  have hPVS_2 : P_rat * V_rat * S_rat ≤ 2 := by linarith [(abs_le.mp hPVS_err).2]
  set sc2 : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant) / z₀
  have hsc2_pos : 0 < sc2 := by dsimp [sc2]; positivity
  have hsc2_le : sc2 ≤ B_k := by
    have hexp1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    dsimp [sc2, B_k]
    calc 2 * Real.exp (-Real.eulerMascheroniConstant) / z₀ ≤ 2 * 1 / z_min :=
          div_le_div₀ (by positivity) (by linarith) hz_min hz₀_lo
      _ ≤ 4 / z_min := div_le_div_of_nonneg_right (by norm_num) hz_min.le
  set M_scale : ℝ := (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (1 / (e.totient : ℝ))
  have hMscale_nn : 0 ≤ M_scale := by dsimp [M_scale]; positivity
  have hXeV : X_e * eulerProd chenG (Q ∪ P') = (P_rat * V_rat * S_rat) * sc2 * M_scale := by
    rw [hQP]
    have hP : piCount X = P_rat * ((X : ℝ) / Real.log (X : ℝ)) := by
      dsimp [P_rat]; field_simp [hXpos.ne', hlogX.ne']
    have hV : eulerProd chenG (siftPrimes M_mod 1 z) = V_rat * V_base := by
      dsimp [V_rat]; field_simp [hVbase_pos.ne']
    have hSr : singularFactor M_mod 1 = S_rat * singularFactor M_even 1 := by
      dsimp [S_rat]; field_simp [hsf_even_pos.ne']
    have hetot : (e.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr he1).ne'
    dsimp [X_e, sc2, M_scale]; rw [hP, hV]; dsimp [V_base]; rw [hSr, hlogz]
    field_simp [hetot, hlogX.ne', hz₀_pos.ne']
  rw [mul_assoc _ X_e, hXeV, hs_eq, hQP] at hub
  have hF_scale : buchstabF cBuchstab (rem_s / z₀) * ((P_rat * V_rat * S_rat) * sc2) =
      (P_rat * V_rat * S_rat) * (4 * u_F (rem_s / z₀) / rem_s) := by
    have hrems_pos : 0 < rem_s := lt_of_lt_of_le hz₀_pos hrems_ge
    have h1 := buchstabF_cBuchstab_mul_exp_neg_gamma (s := rem_s / z₀) (div_pos hrems_pos hz₀_pos).ne'
    dsimp [sc2]
    calc buchstabF cBuchstab (rem_s / z₀) * (P_rat * V_rat * S_rat * (2 * Real.exp (-Real.eulerMascheroniConstant) / z₀))
        = (P_rat * V_rat * S_rat) * ((buchstabF cBuchstab (rem_s / z₀) * Real.exp (-Real.eulerMascheroniConstant)) * (2 / z₀)) := by ring
      _ = (P_rat * V_rat * S_rat) * ((2 * u_F (rem_s / z₀) / (rem_s / z₀)) * (2 / z₀)) := by rw [h1]
      _ = (P_rat * V_rat * S_rat) * (4 * u_F (rem_s / z₀) / rem_s) := by
          congr 1; field_simp [hz₀_pos.ne', hrems_pos.ne']; ring
  have hKs_bd : 0 ≤ 4 * u_F (rem_s / z₀) / rem_s ∧ 4 * u_F (rem_s / z₀) / rem_s ≤ B_k := by
    have hrems_pos : 0 < rem_s := lt_of_lt_of_le hz₀_pos hrems_ge
    have hs1 : 1 ≤ rem_s / z₀ := (one_le_div hz₀_pos).mpr hrems_ge
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (u_F_nonneg (by positivity))) hrems_pos.le, ?_⟩
    calc 4 * u_F (rem_s / z₀) / rem_s ≤ 4 * (rem_s / z₀) / rem_s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (u_F_le_self hs1) (by norm_num)) hrems_pos.le
      _ = 4 / z₀ := by field_simp [hrems_pos.ne', hz₀_pos.ne']
      _ ≤ B_k := div_le_div_of_nonneg_left (by norm_num) hz_min hz₀_lo
  have hkern_diff : |4 * u_F (rem_s / z₀) / rem_s - 4 * u_F (rem / z₀) / rem| ≤ δ_k / 3 := by
    have hdist : dist rem_s rem < δ_uc := by
      rw [Real.dist_eq, show rem_s - rem = -Δ_Q by dsimp [rem_s]; ring, abs_neg, abs_of_nonneg hΔQ_nn]
      exact hΔQ_uc
    exact (Real.dist_eq _ _ ▸ hδuc rem_s ⟨hrems_ge, hrems_le⟩ rem ⟨by linarith, hrem_hi⟩ hdist).le
  have hPVS_kern : |(P_rat * V_rat * S_rat) * (4 * u_F (rem_s / z₀) / rem_s) - 4 * u_F (rem_s / z₀) / rem_s| ≤ δ_k / 3 := by
    rw [show (P_rat * V_rat * S_rat) * (4 * u_F (rem_s / z₀) / rem_s) - 4 * u_F (rem_s / z₀) / rem_s =
      (P_rat * V_rat * S_rat - 1) * (4 * u_F (rem_s / z₀) / rem_s) by ring, abs_mul, abs_of_nonneg hKs_bd.1]
    calc |P_rat * V_rat * S_rat - 1| * (4 * u_F (rem_s / z₀) / rem_s)
        ≤ (4 * δ_LV) * B_k := mul_le_mul hPVS_err hKs_bd.2 hKs_bd.1 (by positivity)
      _ ≤ (4 * (δ_k * z_min / 64)) * (4 / z_min) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hBk_pos.le
      _ = δ_k / 4 := by field_simp [hz_min.ne']; ring
      _ ≤ δ_k / 3 := by linarith
  set err1 : ℝ := ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / z₀)
  have herr1_bd : err1 * ((P_rat * V_rat * S_rat) * sc2) ≤ δ_k / 3 := by
    have hC1_nn : 0 ≤ C1_bjs constDecaySeq ε :=
      tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
    have hh_le := SieveDirect.exp_two_mul_h_bjs_le_one (div_nonneg (lt_of_lt_of_le hz₀_pos hrems_ge).le hz₀_pos.le)
    have herr1_nn : 0 ≤ err1 := by dsimp [err1]; have := h_bjs_nonneg (rem_s / z₀); positivity
    have herr1_le : err1 ≤ ε * SieveDirect.bjsLyapBound := by
      calc err1 = (ε * C1_bjs constDecaySeq ε) * (Real.exp 2 * h_bjs (rem_s / z₀)) := by dsimp [err1]; ring
        _ ≤ (ε * C1_bjs constDecaySeq ε) * 1 := mul_le_mul_of_nonneg_left hh_le (by positivity)
        _ ≤ ε * SieveDirect.bjsLyapBound := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (SieveDirect.C1_bjs_le_lyapBound hε0 hε74) hε0.le
    have hsc_prod : (P_rat * V_rat * S_rat) * sc2 ≤ 2 * B_k :=
      mul_le_mul hPVS_2 hsc2_le hsc2_pos.le (by norm_num)
    have hlyap_nn := SieveDirect.bjsLyapBound_nonneg
    calc err1 * ((P_rat * V_rat * S_rat) * sc2)
        ≤ (ε * SieveDirect.bjsLyapBound) * (2 * B_k) :=
          mul_le_mul herr1_le hsc_prod (by positivity) (by positivity)
      _ ≤ ((δ_k / (16 * B_k * (SieveDirect.bjsLyapBound + 1))) * SieveDirect.bjsLyapBound) * (2 * B_k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hlyap_nn) (by positivity)
      _ = (δ_k / 8) * (SieveDirect.bjsLyapBound / (SieveDirect.bjsLyapBound + 1)) := by
          field_simp [hBk_pos.ne', (by positivity : SieveDirect.bjsLyapBound + 1 ≠ 0)]; ring
      _ ≤ (δ_k / 8) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ ≤ δ_k / 3 := by linarith
  have hcoeff : (buchstabF cBuchstab (rem_s / z₀) + err1) * ((P_rat * V_rat * S_rat) * sc2) ≤
      4 * u_F (rem / z₀) / rem + δ_k := by
    rw [add_mul, hF_scale]
    linarith [(abs_le.mp hPVS_kern).2, (abs_le.mp hkern_diff).2, herr1_bd]
  have hmul_sc := mul_le_mul_of_nonneg_right hcoeff hMscale_nn
  have hub' : sieveCount I_e (fun _ => (1 : ℝ)) (siftPrimes M_mod 1 z) ≤
      ((buchstabF cBuchstab (rem_s / z₀) + err1) * ((P_rat * V_rat * S_rat) * sc2)) * M_scale +
        SieveDirect.riRemX I_e (fun _ => (1 : ℝ)) (gProd chenG) X_e Q P' (DPlus D_sieve) := by
    simpa [err1, mul_assoc] using hub
  dsimp only [M_scale] at hmul_sc hub'
  linarith

/-- Uniform BJS linear sieve lower bound on the full shifted sequence `I` at `z = X ^ α`
when `2 * α + δ_gap ≤ θ ≤ 1`. -/
theorem sublattice_bjs_lower {α θ δ_gap δ_k : ℝ}
    (hα : 0 < α) (hθ_lo : 2 * α + δ_gap ≤ θ) (hθ_hi : θ ≤ 1)
    (hgap : 0 < δ_gap) (hδk : 0 < δ_k) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ (X M_even : ℕ) (S : ShiftedPrimeSetup X M_even),
      X₀ ≤ X →
      (4 * u_f (θ / α) / θ - δ_k) *
        (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) -
      ∑ m_s ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, (ehError X S.a_fn m_s + S.B_err) ≤
      sieveCount (S.cand.image S.shift) (fun _ => (1 : ℝ)) (siftPrimes M_even 1 ((X : ℝ) ^ α)) := by
  set B_k : ℝ := 4 / α
  have hBk_pos : 0 < B_k := div_pos (by norm_num) hα
  set ε : ℝ := min (1 / 74) (δ_k / (16 * B_k * (SieveDirect.bjsLyapBound + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  obtain ⟨u₀, _, hMert⟩ := chen_allLevelsMertensCond hε0
  have hkern_cont : ContinuousOn (fun r : ℝ => 4 * u_f (r / α) / r) (Set.Icc (2 * α) 1) := by
    refine ContinuousOn.div (continuousOn_const.mul
      (u_f_continuousOn.comp (continuousOn_id.div_const α) ?_)) continuousOn_id ?_
    · intro r hr; change 0 < r / α; exact div_pos (by linarith [hr.1]) hα
    · intro r hr; change r ≠ 0; linarith [hr.1]
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hkern_cont
  obtain ⟨δ_uc, hδuc_pos, hδuc⟩ := Metric.uniformContinuousOn_iff.mp huc (δ_k / 3) (by positivity)
  set δ_LV : ℝ := min (1 / 8) (δ_k * α / 64)
  have hδLV : 0 < δ_LV := lt_min (by norm_num) (by positivity)
  obtain ⟨X_pnt, hXpnt4, hXpnt⟩ := pnt_ratio_asymp hδLV
  obtain ⟨X_V, _, hXV⟩ := eulerProd_siftPrimes_asymp_general hα hδLV
  set Δ_lim : ℝ := min (δ_gap / 2) (δ_uc / 2)
  have hΔlim : 0 < Δ_lim := lt_min (half_pos hgap) (half_pos hδuc_pos)
  set X_Q : ℕ := max 4 (Nat.ceil (Real.exp ((Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim)))
  refine ⟨max X_pnt (max X_V X_Q), le_trans hXpnt4 (le_max_left _ _),
    fun X M_even S hX => ?_⟩
  have hX4 : 4 ≤ X := hXpnt4.trans ((le_max_left _ _).trans hX)
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hX1
  have hCQ_pos := SieveDirect.prodSmallPrimes_pos u₀
  set Δ_Q : ℝ := Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (X : ℝ)
  have hΔQ_nn : 0 ≤ Δ_Q := div_nonneg (Real.log_nonneg (SieveDirect.prodSmallPrimes_ge_one u₀)) hlogX.le
  have hΔQ_lt : Δ_Q < Δ_lim := by
    have hlog_ge : (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim ≤ Real.log (X : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by
          exact_mod_cast (le_max_right 4 _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hX))))
    dsimp [Δ_Q]; rw [div_lt_iff₀ hlogX]
    have h := mul_le_mul_of_nonneg_left hlog_ge hΔlim.le
    rw [mul_div_cancel₀ _ hΔlim.ne'] at h
    linarith
  have hΔQ_gap : Δ_Q < δ_gap / 2 := lt_of_lt_of_le hΔQ_lt (min_le_left _ _)
  have hΔQ_uc : Δ_Q < δ_uc := lt_of_lt_of_le hΔQ_lt ((min_le_right _ _).trans (by linarith))
  set z : ℝ := (X : ℝ) ^ α
  have hz1 : 1 < z := Real.one_lt_rpow hX1 hα
  set D_sieve : ℝ := (X : ℝ) ^ θ / ((1 : ℝ) * SieveDirect.prodSmallPrimes u₀)
  have hD_pos : 0 < D_sieve := by dsimp [D_sieve]; positivity
  set rem_s : ℝ := θ - Δ_Q
  have hlogD : Real.log D_sieve = rem_s * Real.log (X : ℝ) := by
    dsimp [D_sieve, rem_s, Δ_Q]
    rw [one_mul, Real.log_div (Real.rpow_pos_of_pos hXpos θ).ne' hCQ_pos.ne', Real.log_rpow hXpos θ]
    field_simp [hlogX.ne']
  have hlogz : Real.log z = α * Real.log (X : ℝ) := Real.log_rpow hXpos α
  have hs_eq : Real.log D_sieve / Real.log z = rem_s / α := by
    rw [hlogD, hlogz]; field_simp [hlogX.ne', hα.ne']
  have hrems_ge2 : 2 * α ≤ rem_s := by dsimp [rem_s]; linarith
  have hrems_le1 : rem_s ≤ 1 := by dsimp [rem_s]; linarith
  have hDz2 : z ^ 2 ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by positivity) hD_pos, Real.log_pow, hlogz, hlogD]
    push_cast
    calc 2 * (α * Real.log (X : ℝ)) = (2 * α) * Real.log (X : ℝ) := by ring
      _ ≤ rem_s * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hrems_ge2 hlogX.le
  have hDz : z ≤ D_sieve := (le_self_pow₀ hz1.le (by decide : 2 ≠ 0)).trans hDz2
  set Q : Finset ℕ := (siftPrimes M_even 1 z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (siftPrimes M_even 1 z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' :=
    Finset.disjoint_left.mpr fun p h1 h2 => by linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hQP : Q ∪ P' = siftPrimes M_even 1 z := by
    ext p; simp only [Q, P', Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
  have hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀ := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hs, hpu⟩; rcases Finset.mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ eulerProd chenG Q := Finset.prod_nonneg fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ chenG p ∧ chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  set I_full : Finset ℕ := S.cand.image S.shift
  have hI_eq : I_full.filter (fun n => 1 ∣ n) = I_full := by ext n; simp
  have hMX2 : (M_even : ℝ) ≤ (X : ℝ) ^ (2 : ℝ) :=
    S.hMX.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num : (1 : ℝ) ≤ 2))
  set X_1 : ℝ := piCount X / ((1 : ℕ).totient : ℝ)
  have hX1_nn : 0 ≤ X_1 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlb := SieveDirect.lower_explicit_with_X (I := I_full.filter (fun n => 1 ∣ n)) hdisj
    (fun _ => (1 : ℝ)) chenG hX1_nn
    hz1 hDz2 hε0 hε74 (fun _ _ => zero_le_one) hprime hQ_V hP'_lt hg (hMert M_even 1 z)
  dsimp only [X_1] at hlb
  have hrem_bd := riRemX_le_eh_sum (θ := θ) S hdisj hQP hQ_sub (dvd_refl M_even) le_rfl (Nat.coprime_one_left _)
    (fun p hp h1 => (Finset.mem_filter.mp hp).2.1.not_dvd_one h1)
    rfl (DMinus D_sieve)
    fun S₁ hS₁ T₁ hT₁ => (riRemMinus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz)
      (fun p hp => lt_of_lt_of_le (hP'_lt p hp) hDz) hS₁ hT₁).2.2
  rw [Nat.div_one] at hrem_bd
  simp_rw [one_mul] at hrem_bd
  rw [hI_eq] at hlb hrem_bd
  rw [Nat.totient_one, Nat.cast_one, div_one] at hlb hrem_bd
  set P_rat : ℝ := piCount X / ((X : ℝ) / Real.log (X : ℝ))
  set V_base : ℝ := 2 * singularFactor M_even 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  set V_rat : ℝ := eulerProd chenG (siftPrimes M_even 1 z) / V_base
  have hVbase_pos : 0 < V_base :=
    div_pos (mul_pos (mul_pos (by norm_num) (singularFactor_pos M_even 1)) (Real.exp_pos _)) (Real.log_pos hz1)
  have hP_err : |P_rat - 1| ≤ δ_LV := hXpnt X ((le_max_left _ _).trans hX)
  have hV_err : |V_rat - 1| ≤ δ_LV :=
    hXV X M_even z (((le_max_left _ _).trans (le_max_right _ _)).trans hX) (by linarith [S.hM2]) hMX2 le_rfl
  have h18 : δ_LV ≤ 1 / 8 := min_le_left _ _
  have hPb := abs_le.mp hP_err; have hVb := abs_le.mp hV_err
  have hPV_err : |P_rat * V_rat - 1| ≤ 3 * δ_LV := by
    have hVabs : |V_rat| ≤ 9 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht1 : |(P_rat - 1) * V_rat| ≤ (9 / 8) * δ_LV := by
      rw [abs_mul]
      calc |P_rat - 1| * |V_rat| ≤ δ_LV * (9 / 8) := by gcongr
        _ = (9 / 8) * δ_LV := by ring
    rw [show P_rat * V_rat - 1 = (P_rat - 1) * V_rat + (V_rat - 1) by ring]
    linarith [abs_add_le ((P_rat - 1) * V_rat) (V_rat - 1)]
  have hPV_2 : P_rat * V_rat ≤ 2 := by linarith [(abs_le.mp hPV_err).2]
  set sc2 : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant) / α
  have hsc2_pos : 0 < sc2 := by dsimp [sc2]; positivity
  have hsc2_le : sc2 ≤ B_k := by
    have hexp1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    dsimp [sc2, B_k]
    exact div_le_div_of_nonneg_right (by linarith) hα.le
  set M_scale : ℝ := singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
  have hMscale_nn : 0 ≤ M_scale := by dsimp [M_scale]; have := singularFactor_pos M_even 1; positivity
  have hXeV : piCount X * eulerProd chenG (Q ∪ P') = (P_rat * V_rat) * sc2 * M_scale := by
    rw [hQP]
    have hP : piCount X = P_rat * ((X : ℝ) / Real.log (X : ℝ)) := by
      dsimp [P_rat]; field_simp [hXpos.ne', hlogX.ne']
    have hV : eulerProd chenG (siftPrimes M_even 1 z) = V_rat * V_base := by
      dsimp [V_rat]; field_simp [hVbase_pos.ne']
    dsimp [sc2, M_scale]; rw [hP, hV]; dsimp [V_base]; rw [hlogz]
    field_simp [hlogX.ne', hα.ne']
  rw [mul_assoc _ (piCount X), hXeV, hs_eq, hQP] at hlb
  have hf_scale : buchstabf cBuchstab (rem_s / α) * ((P_rat * V_rat) * sc2) =
      (P_rat * V_rat) * (4 * u_f (rem_s / α) / rem_s) := by
    have hrems_pos : 0 < rem_s := by linarith
    have h1 := buchstabf_cBuchstab_mul_exp_neg_gamma (s := rem_s / α) (div_pos hrems_pos hα).ne'
    dsimp [sc2]
    calc buchstabf cBuchstab (rem_s / α) * (P_rat * V_rat * (2 * Real.exp (-Real.eulerMascheroniConstant) / α))
        = (P_rat * V_rat) * ((buchstabf cBuchstab (rem_s / α) * Real.exp (-Real.eulerMascheroniConstant)) * (2 / α)) := by ring
      _ = (P_rat * V_rat) * ((2 * u_f (rem_s / α) / (rem_s / α)) * (2 / α)) := by rw [h1]
      _ = (P_rat * V_rat) * (4 * u_f (rem_s / α) / rem_s) := by
          congr 1; field_simp [hα.ne', hrems_pos.ne']; ring
  have hKs_bd : 0 ≤ 4 * u_f (rem_s / α) / rem_s ∧ 4 * u_f (rem_s / α) / rem_s ≤ B_k := by
    have hrems_pos : 0 < rem_s := by linarith
    have hs1 : 1 ≤ rem_s / α := (one_le_div hα).mpr (by linarith)
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (u_f_nonneg _)) hrems_pos.le, ?_⟩
    calc 4 * u_f (rem_s / α) / rem_s ≤ 4 * (rem_s / α) / rem_s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (u_f_le_self hs1) (by norm_num)) hrems_pos.le
      _ = B_k := by dsimp [B_k]; field_simp [hrems_pos.ne', hα.ne']
  have hkern_diff : |4 * u_f (rem_s / α) / rem_s - 4 * u_f (θ / α) / θ| ≤ δ_k / 3 := by
    have hdist : dist rem_s θ < δ_uc := by
      rw [Real.dist_eq, show rem_s - θ = -Δ_Q by dsimp [rem_s]; ring, abs_neg, abs_of_nonneg hΔQ_nn]
      exact hΔQ_uc
    exact (Real.dist_eq _ _ ▸ hδuc rem_s ⟨hrems_ge2, hrems_le1⟩ θ ⟨by linarith, hθ_hi⟩ hdist).le
  have hPV_kern : |(P_rat * V_rat) * (4 * u_f (rem_s / α) / rem_s) - 4 * u_f (rem_s / α) / rem_s| ≤ δ_k / 3 := by
    rw [show (P_rat * V_rat) * (4 * u_f (rem_s / α) / rem_s) - 4 * u_f (rem_s / α) / rem_s =
      (P_rat * V_rat - 1) * (4 * u_f (rem_s / α) / rem_s) by ring, abs_mul, abs_of_nonneg hKs_bd.1]
    calc |P_rat * V_rat - 1| * (4 * u_f (rem_s / α) / rem_s)
        ≤ (3 * δ_LV) * B_k := mul_le_mul hPV_err hKs_bd.2 hKs_bd.1 (by positivity)
      _ ≤ (3 * (δ_k * α / 64)) * (4 / α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hBk_pos.le
      _ = (3 / 16) * δ_k := by field_simp [hα.ne']; ring
      _ ≤ δ_k / 3 := by linarith
  set err2 : ℝ := ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / α)
  have herr2_bd : err2 * ((P_rat * V_rat) * sc2) ≤ δ_k / 3 := by
    have hC2_nn : 0 ≤ C2_bjs constDecaySeq ε :=
      tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
    have hh_le := SieveDirect.exp_two_mul_h_bjs_le_one (s := rem_s / α) (div_nonneg (by linarith) hα.le)
    have herr2_le : err2 ≤ ε * SieveDirect.bjsLyapBound := by
      calc err2 = (ε * C2_bjs constDecaySeq ε) * (Real.exp 2 * h_bjs (rem_s / α)) := by dsimp [err2]; ring
        _ ≤ (ε * C2_bjs constDecaySeq ε) * 1 := mul_le_mul_of_nonneg_left hh_le (by positivity)
        _ ≤ ε * SieveDirect.bjsLyapBound := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (SieveDirect.C2_bjs_le_lyapBound hε0 hε74) hε0.le
    have hPV_nn : 0 ≤ P_rat * V_rat := by linarith [(abs_le.mp hPV_err).1]
    have hsc_prod : (P_rat * V_rat) * sc2 ≤ 2 * B_k :=
      mul_le_mul hPV_2 hsc2_le hsc2_pos.le (by norm_num)
    have hlyap_nn := SieveDirect.bjsLyapBound_nonneg
    calc err2 * ((P_rat * V_rat) * sc2)
        ≤ (ε * SieveDirect.bjsLyapBound) * (2 * B_k) :=
          mul_le_mul herr2_le hsc_prod (by positivity) (by positivity)
      _ ≤ ((δ_k / (16 * B_k * (SieveDirect.bjsLyapBound + 1))) * SieveDirect.bjsLyapBound) * (2 * B_k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hlyap_nn) (by positivity)
      _ = (δ_k / 8) * (SieveDirect.bjsLyapBound / (SieveDirect.bjsLyapBound + 1)) := by
          field_simp [hBk_pos.ne', (by positivity : SieveDirect.bjsLyapBound + 1 ≠ 0)]; ring
      _ ≤ (δ_k / 8) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ ≤ δ_k / 3 := by linarith
  have hcoeff : 4 * u_f (θ / α) / θ - δ_k ≤ (buchstabf cBuchstab (rem_s / α) - err2) * ((P_rat * V_rat) * sc2) := by
    rw [sub_mul, hf_scale]
    linarith [(abs_le.mp hPV_kern).1, (abs_le.mp hkern_diff).1, herr2_bd]
  have hmul_sc := mul_le_mul_of_nonneg_right hcoeff hMscale_nn
  have hlb' : ((buchstabf cBuchstab (rem_s / α) - err2) * ((P_rat * V_rat) * sc2)) * M_scale -
      SieveDirect.riRemX I_full (fun _ => (1 : ℝ)) (gProd chenG) (piCount X) Q P' (DMinus D_sieve) ≤
      sieveCount I_full (fun _ => (1 : ℝ)) (siftPrimes M_even 1 z) := by
    simpa [err2, mul_assoc] using hlb
  dsimp only [M_scale] at hmul_sc hlb'
  linarith

/-! ### Section 5: Master Unified Asymptotic Theorem on `ShiftedPrimeSetup` -/

open scoped Classical

private lemma card_nonSquarefree_rough_le {X : ℕ} {α : ℝ} (hX4 : 4 ≤ X) (_hα : 0 < α)
    (hXα : 2 ≤ (X : ℝ) ^ α) (I : Finset ℕ)
    (hI_bd : ∀ m ∈ I, 1 ≤ m ∧ m ≤ X)
    (hrough : ∀ m ∈ I, ∀ p : ℕ, p.Prime → p ∣ m → (X : ℝ) ^ α ≤ (p : ℝ)) :
    (((I.filter (fun m => ¬ Squarefree m)).card : ℕ) : ℝ) ≤ (X : ℝ) / ((X : ℝ) ^ α - 1) := by
  set R₀ : ℕ := Nat.ceil ((X : ℝ) ^ α)
  have hR₀2 : 2 ≤ R₀ := by exact_mod_cast hXα.trans (Nat.le_ceil _)
  have hsub : I.filter (fun m => ¬ Squarefree m) ⊆
      (Finset.Icc R₀ (Nat.sqrt X)).biUnion (fun r => (Finset.Icc 1 X).filter (fun m => r ^ 2 ∣ m)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hnsq⟩
    obtain ⟨hm1, hmX⟩ := hI_bd m hmI
    have hex : ∃ r : ℕ, r.Prime ∧ r * r ∣ m := by
      by_contra h; push Not at h
      exact hnsq (Nat.squarefree_iff_prime_squarefree.mpr fun r hr => h r hr)
    rcases hex with ⟨r, hrP, hrr⟩
    have hrm : r ∣ m := dvd_trans (dvd_mul_left r r) hrr
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hrough m hmI r hrP hrm),
      Nat.le_sqrt.mpr ((Nat.le_of_dvd hm1 hrr).trans hmX)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmX⟩, by simpa [sq] using hrr⟩⟩
  have hdiv_card : ∀ d : ℕ, 0 < d → (((Finset.Icc 1 X).filter (fun m => d ∣ m)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    intro d hd
    have hnat : ((Finset.Icc 1 X).filter (fun m => d ∣ m)).card ≤ (Finset.Icc 1 (X / d)).card := by
      refine Finset.card_le_card_of_injOn (fun m => m / d) (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ heq => ?_)
      · rcases Finset.mem_filter.mp hm with ⟨hI, hdm⟩
        rcases Finset.mem_Icc.mp hI with ⟨hm1, hmX⟩
        rcases hdm with ⟨k, rfl⟩
        have hk1 : 1 ≤ k := Nat.pos_of_mul_pos_left (by omega : 0 < d * k)
        dsimp only
        rw [Nat.mul_div_right k hd]
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨hk1, by rw [← Nat.mul_div_right k hd]; exact Nat.div_le_div_right hmX⟩)
      · dsimp only at heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2
        rw [← h1, ← h2, heq]
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hnat
    exact (by exact_mod_cast hnat : (((Finset.Icc 1 X).filter _).card : ℝ) ≤ ((X / d : ℕ) : ℝ)).trans
      Nat.cast_div_le
  have hcard_le : (((I.filter (fun m => ¬ Squarefree m)).card : ℕ) : ℝ) ≤
      (X : ℝ) * ∑ r ∈ Finset.Icc R₀ (Nat.sqrt X), (1 : ℝ) / (r : ℝ) ^ 2 := by
    have h1 : (I.filter (fun m => ¬ Squarefree m)).card ≤
        ∑ r ∈ Finset.Icc R₀ (Nat.sqrt X), ((Finset.Icc 1 X).filter (fun m => r ^ 2 ∣ m)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (((I.filter (fun m => ¬ Squarefree m)).card : ℕ) : ℝ)
        ≤ ∑ r ∈ Finset.Icc R₀ (Nat.sqrt X), (((Finset.Icc 1 X).filter (fun m => r ^ 2 ∣ m)).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ r ∈ Finset.Icc R₀ (Nat.sqrt X), (X : ℝ) / (r : ℝ) ^ 2 := Finset.sum_le_sum fun r hr => by
          have hrpos : 0 < r ^ 2 := pow_pos (by have := (Finset.mem_Icc.mp hr).1; omega) 2
          simpa [Nat.cast_pow] using hdiv_card (r ^ 2) hrpos
      _ = (X : ℝ) * ∑ r ∈ Finset.Icc R₀ (Nat.sqrt X), (1 : ℝ) / (r : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
  -- Telescoping `∑_{r = R₀}^B 1 / r^2 ≤ 1 / (R₀ - 1)`
  have htele_sq : ∑ r ∈ Finset.Icc R₀ (Nat.sqrt X), (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((R₀ : ℝ) - 1) := by
    have hR₀R : (2 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀2
    by_cases hab : R₀ ≤ Nat.sqrt X
    · have hle : ∑ r ∈ Finset.Icc R₀ (Nat.sqrt X), (1 : ℝ) / (r : ℝ) ^ 2 ≤
          ∑ r ∈ Finset.Icc R₀ (Nat.sqrt X), (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) :=
        Finset.sum_le_sum fun r hr => by
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hR₀2.trans (Finset.mem_Icc.mp hr).1
          rw [show 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / ((r : ℝ) * ((r : ℝ) - 1)) by
            field_simp [(by linarith : (r : ℝ) ≠ 0), (by linarith : (r : ℝ) - 1 ≠ 0)]; ring]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      have htele : ∀ k : ℕ, R₀ ≤ k →
          ∑ r ∈ Finset.Icc R₀ k, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) = 1 / ((R₀ : ℝ) - 1) - 1 / (k : ℝ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [show Finset.Icc R₀ (m + 1) = insert (m + 1) (Finset.Icc R₀ m) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), ih]
          push_cast; ring
      rw [htele (Nat.sqrt X) hab] at hle
      have : (0 : ℝ) ≤ 1 / (Nat.sqrt X : ℝ) := by positivity
      linarith
    · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; exact one_div_nonneg.mpr (by linarith)
  have hceil_ge : (X : ℝ) ^ α - 1 ≤ (R₀ : ℝ) - 1 := by dsimp [R₀]; linarith [Nat.le_ceil ((X : ℝ) ^ α)]
  calc (((I.filter (fun m => ¬ Squarefree m)).card : ℕ) : ℝ)
      ≤ (X : ℝ) * (1 / ((R₀ : ℝ) - 1)) := hcard_le.trans (mul_le_mul_of_nonneg_left htele_sq (by positivity))
    _ ≤ (X : ℝ) * (1 / ((X : ℝ) ^ α - 1)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) hceil_ge) (by positivity)
    _ = (X : ℝ) / ((X : ℝ) ^ α - 1) := mul_one_div _ _

private lemma hex_T2_bin_bound {α β δ δ_k : ℝ} {M : ℕ}
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hα_le_β : α ≤ β) (hα_lt1 : α < 1)
    (hδ_pos : 0 < δ) (hδk_pos : 0 < δ_k)
    (hprops_T2 : β < 1 / 2 → ∀ j : ℕ, j < M →
      0 < gridT2 β M j ∧ gridT2 β M j < gridT2 β M (j + 1) ∧
      β ≤ gridT2 β M j ∧ gridT2 β M (j + 1) ≤ 1 / 2 ∧
      min β (7 / 16) ≤ gridZ2 β δ M j ∧ gridZ2 β δ M j ≤ gridT2 β M j ∧
      gridZ2 β δ M j + δ ≤ 1 - δ - gridT2 β M (j + 1))
    (j : ℕ) :
    ∃ X_u2 : ℕ, 4 ≤ X_u2 ∧
      (β < 1 / 2 → j < M → ∀ (X M_even : ℕ) (S : ShiftedPrimeSetup X M_even), X_u2 ≤ X →
        (∑ q₁ ∈ (primeBin X (gridT2 β M j) (gridT2 β M (j + 1))).filter (fun p => ¬ p ∣ M_even),
          sieveCount ((S.cand.image S.shift).filter (fun n => q₁ ∣ n)) (fun _ => (1 : ℝ))
            (siftPrimes M_even 1 ((X : ℝ) ^ gridZ2 β δ M j))) ≤
        (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
          (4 * (∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)),
            (1 / u₁) * (u_F (((1 - δ) - u₁) / gridZ2 β δ M j) / ((1 - δ) - u₁))) +
            δ_k * ((Real.log (1 / α) + 3) ^ 2 + 1)) +
        ∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 - δ)⌋₊, ((k.divisors.card : ℝ) ^ 2) * (ehError X S.a_fn k + S.B_err)) := by
  set θ : ℝ := 1 - δ
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  set z_min : ℝ := min α (min β (1 / 4))
  have hz_min_pos : 0 < z_min := lt_min hα_pos (lt_min hβ_pos (by norm_num))
  set L_box : ℝ := (Real.log (1 / α) + 3) ^ 2
  by_cases hcond : β < 1 / 2 ∧ j < M
  · rcases hcond with ⟨hβ_lt, hjM⟩
    obtain ⟨ht_pos, ht_lt, ht_ge, ht1_le, hz_ge, hz_le_t, hz_rem⟩ := hprops_T2 hβ_lt j hjM
    have hz_lo : z_min ≤ gridZ2 β δ M j :=
      (min_le_right α _).trans ((le_min (min_le_left _ _)
        ((min_le_right _ _).trans (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16))).trans hz_ge)
    have hz_hi : gridZ2 β δ M j ≤ 1 := hz_le_t.trans (ht_lt.le.trans (ht1_le.trans (by norm_num)))
    have hz_pos : 0 < gridZ2 β δ M j := lt_of_lt_of_le hz_min_pos hz_lo
    obtain ⟨X₁, hX₁4, h_ub⟩ := sublattice_bjs_upper hz_min_pos hz_lo hz_hi hθ1 hδ_pos hδk_pos
    let Φ : ℝ → ℝ := fun r => 4 * u_F (r / gridZ2 β δ M j) / r + δ_k
    have hΦ_cont : ContinuousOn Φ (Set.Icc (θ - ([(gridT2 β M j, gridT2 β M (j + 1))].map Prod.snd).sum)
        (θ - ([(gridT2 β M j, gridT2 β M (j + 1))].map Prod.fst).sum)) := by
      refine (ContinuousOn.div (continuousOn_const.mul
        (u_F_continuousOn.comp (continuousOn_id.div_const _) ?_)) continuousOn_id ?_).add continuousOn_const
      · intro r hr; simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hr
        change 0 < r / gridZ2 β δ M j; exact div_pos (by dsimp [θ] at hr; linarith [hr.1]) hz_pos
      · intro r hr; simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hr
        change r ≠ 0; dsimp [θ] at hr; linarith [hr.1]
    have hbox : ∀ ab ∈ [(gridT2 β M j, gridT2 β M (j + 1))], 0 < ab.1 ∧ ab.1 < ab.2 := by
      intro ab hab; simp only [List.mem_singleton] at hab; subst hab; exact ⟨ht_pos, ht_lt⟩
    obtain ⟨X₂, h_box⟩ := prime_reciprocal_box_integral_weighted [(gridT2 β M j, gridT2 β M (j + 1))]
      θ θ hbox hΦ_cont 0 δ_k hδk_pos
    refine ⟨max X₁ X₂, le_trans hX₁4 (le_max_left _ _), fun _ _ X M_even S hX => ?_⟩
    have hX_1 : X₁ ≤ X := (le_max_left _ _).trans hX
    have hX_2 : X₂ ≤ X := (le_max_right _ _).trans hX
    have hX4 : 4 ≤ X := hX₁4.trans hX_1
    have hMX2 : (M_even : ℝ) ≤ (X : ℝ) ^ (2 : ℝ) :=
      S.hMX.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num : (1 : ℝ) ≤ 2))
    set B_j := (primeBin X (gridT2 β M j) (gridT2 β M (j + 1))).filter (fun p => ¬ p ∣ M_even)
    have hpt_q : ∀ q₁ ∈ B_j,
        sieveCount ((S.cand.image S.shift).filter (fun n => q₁ ∣ n)) (fun _ => (1 : ℝ))
          (siftPrimes M_even 1 ((X : ℝ) ^ gridZ2 β δ M j)) ≤
        (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
          ((1 / ((q₁ : ℝ) - 1)) * Φ (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ))) +
        ∑ m_s ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / q₁), (ehError X S.a_fn (q₁ * m_s) + S.B_err) := by
      intro q₁ hq₁
      rcases Finset.mem_filter.mp hq₁ with ⟨hpb, hndvd⟩
      rcases mem_primeBin_iff.mp hpb with ⟨hqP, hq_lo, _⟩
      have hlogq := log_div_log_mem_Ico_of_mem_primeBin (by omega) hpb
      have hcop_q : Nat.Coprime q₁ M_even := hqP.coprime_iff_not_dvd.mpr hndvd
      have hesift : ∀ p ∈ siftPrimes M_even 1 ((X : ℝ) ^ gridZ2 β δ M j), ¬ p ∣ q₁ := fun p hp hpq => by
        have hpP := (Finset.mem_filter.mp hp).2.1
        have heq := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp hpq; subst heq
        have hplt : (p : ℝ) < (X : ℝ) ^ gridZ2 β δ M j :=
          Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
        have hpow : (X : ℝ) ^ gridZ2 β δ M j ≤ (X : ℝ) ^ gridT2 β M j :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) hz_le_t
        linarith
      have hsf_self : |singularFactor M_even 1 / singularFactor M_even 1 - 1| ≤ min (1 / 8) (δ_k * z_min / 64) := by
        rw [div_self (singularFactor_pos M_even 1).ne', sub_self, abs_zero]
        exact le_min (by norm_num) (by positivity)
      have h1 := h_ub X M_even M_even q₁ S hX_1 (by linarith [S.hM2]) (dvd_refl _) hMX2 hsf_self
        hqP.one_le hcop_q hesift (by dsimp [θ]; linarith [hlogq.2])
      dsimp only at h1
      have htot_q : (q₁.totient : ℝ) = (q₁ : ℝ) - 1 := by
        rw [Nat.totient_prime hqP, Nat.cast_sub hqP.one_le, Nat.cast_one]
      rw [htot_q] at h1
      have hrw : (4 * u_F ((θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ)) / gridZ2 β δ M j) /
          (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ)) + δ_k) *
          (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (1 / ((q₁ : ℝ) - 1)) =
          (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
          ((1 / ((q₁ : ℝ) - 1)) * Φ (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ))) := by dsimp [Φ]; ring
      linarith
    have hsum_q := Finset.sum_le_sum hpt_q
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_q
    have hmain_sub : ∑ q₁ ∈ B_j, (1 / ((q₁ : ℝ) - 1)) * Φ (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ)) ≤
        primeIterSumFull X Φ [(gridT2 β M j, gridT2 β M (j + 1))] θ := by
      simp only [primeIterSumFull]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q₁ hpb _ => ?_
      rcases mem_primeBin_iff.mp hpb with ⟨hqP, _, _⟩
      have hlogq := log_div_log_mem_Ico_of_mem_primeBin (by omega) hpb
      have hrem_pos : 0 < θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) := by dsimp [θ]; linarith [hlogq.2]
      have hp2 : (2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hqP.two_le
      have hΦ_nn : 0 ≤ Φ (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ)) :=
        add_nonneg (div_nonneg (mul_nonneg (by norm_num) (u_F_nonneg (div_pos hrem_pos hz_pos))) hrem_pos.le) hδk_pos.le
      exact mul_nonneg (one_div_nonneg.mpr (by linarith)) hΦ_nn
    have hbox_err := (h_box X 1 ∅ θ ⟨le_rfl, le_rfl⟩ hX_2 le_rfl (by norm_num; omega) (by simp)).1
    have hint_split : iterLogIntegral Φ [(gridT2 β M j, gridT2 β M (j + 1))] θ ≤
        4 * (∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)),
          (1 / u₁) * (u_F ((θ - u₁) / gridZ2 β δ M j) / (θ - u₁))) + δ_k * L_box := by
      simp only [iterLogIntegral]
      have hi1 : IntervalIntegrable (fun u₁ => (1 / u₁) * (4 * u_F ((θ - u₁) / gridZ2 β δ M j) / (θ - u₁)))
          volume (gridT2 β M j) (gridT2 β M (j + 1)) := by
        refine (ContinuousOn.mul (continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_).intervalIntegrable_of_Icc ht_lt.le
        refine ContinuousOn.div (continuousOn_const.mul (u_F_continuousOn.comp ((continuousOn_const.sub continuousOn_id).div_const _) ?_))
          (continuousOn_const.sub continuousOn_id) ?_
        · intro x hx; change 0 < (θ - x) / gridZ2 β δ M j; exact div_pos (by dsimp [θ]; linarith [hx.2]) hz_pos
        · intro x hx; change θ - x ≠ 0; dsimp [θ]; linarith [hx.2]
      have hi2 : IntervalIntegrable (fun u₁ => (1 / u₁) * δ_k) volume (gridT2 β M j) (gridT2 β M (j + 1)) :=
        ((continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]).mul continuousOn_const).intervalIntegrable_of_Icc ht_lt.le
      have heq_add : ∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)), (1 / u₁) * Φ (θ - u₁) =
          (∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)), (1 / u₁) * (4 * u_F ((θ - u₁) / gridZ2 β δ M j) / (θ - u₁))) +
          (∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)), (1 / u₁) * δ_k) := by
        rw [← intervalIntegral.integral_add hi1 hi2]
        exact intervalIntegral.integral_congr fun u₁ _ => by dsimp [Φ]; ring
      have hfour : ∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)), (1 / u₁) * (4 * u_F ((θ - u₁) / gridZ2 β δ M j) / (θ - u₁)) =
          4 * ∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)), (1 / u₁) * (u_F ((θ - u₁) / gridZ2 β δ M j) / (θ - u₁)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u₁ _ => by ring
      have hδ_int : ∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)), (1 / u₁) * δ_k ≤ δ_k * L_box := by
        have hderiv : ∀ x ∈ Set.uIcc (gridT2 β M j) (gridT2 β M (j + 1)), HasDerivAt Real.log ((1 : ℝ) / x) x := by
          intro x hx; rw [Set.uIcc_of_le ht_lt.le] at hx
          simpa [one_div] using Real.hasDerivAt_log (by linarith [hx.1] : x ≠ 0)
        have hi_inv : IntervalIntegrable (fun u₁ : ℝ => (1 : ℝ) / u₁) volume (gridT2 β M j) (gridT2 β M (j + 1)) :=
          (continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]).intervalIntegrable_of_Icc ht_lt.le
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi_inv,
          ← Real.log_div (lt_trans ht_pos ht_lt).ne' ht_pos.ne', mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hδk_pos.le
        have hdiv_le : gridT2 β M (j + 1) / gridT2 β M j ≤ 1 / α :=
          div_le_div₀ zero_le_one (ht1_le.trans (by norm_num)) hα_pos (hα_le_β.trans ht_ge)
        have hlog_le : Real.log (gridT2 β M (j + 1) / gridT2 β M j) ≤ Real.log (1 / α) :=
          Real.log_le_log (div_pos (lt_trans ht_pos ht_lt) ht_pos) hdiv_le
        have h1gt : 1 ≤ Real.log (1 / α) + 3 := by
          have : 1 < 1 / α := (one_lt_div hα_pos).mpr hα_lt1
          linarith [Real.log_pos this]
        dsimp [L_box]
        calc Real.log (gridT2 β M (j + 1) / gridT2 β M j)
            ≤ Real.log (1 / α) := hlog_le
          _ ≤ Real.log (1 / α) + 3 := by linarith
          _ = (Real.log (1 / α) + 3) * 1 := (mul_one _).symm
          _ ≤ (Real.log (1 / α) + 3) * (Real.log (1 / α) + 3) :=
              mul_le_mul_of_nonneg_left h1gt (by linarith)
          _ = (Real.log (1 / α) + 3) ^ 2 := (sq _).symm
      rw [heq_add, hfour]; linarith
    have hrem_regroup : ∑ q₁ ∈ B_j, ∑ m_s ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / q₁), (ehError X S.a_fn (q₁ * m_s) + S.B_err) ≤
        ∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 2) * (ehError X S.a_fn k + S.B_err) := by
      have h1 := divisor_regroup_step ⌊(X : ℝ) ^ θ⌋₊ 0 B_j (fun k => ehError X S.a_fn k + S.B_err)
        (fun p hp => (mem_primeBin_iff.mp (Finset.mem_filter.mp hp).1).1.one_le)
        (fun _ => add_nonneg (ehError_nonneg _ _ _) S.hB_nn)
      simp only [pow_zero, one_mul, zero_add, pow_one] at h1
      refine h1.trans (Finset.sum_le_sum fun k hk => ?_)
      have hk1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
        have : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
      have hk_sq : (k.divisors.card : ℝ) ≤ (k.divisors.card : ℝ) ^ 2 := by
        calc (k.divisors.card : ℝ) = (k.divisors.card : ℝ) * 1 := (mul_one _).symm
          _ ≤ (k.divisors.card : ℝ) * (k.divisors.card : ℝ) := mul_le_mul_of_nonneg_left hk1 (by positivity)
          _ = (k.divisors.card : ℝ) ^ 2 := (sq _).symm
      exact mul_le_mul_of_nonneg_right hk_sq (add_nonneg (ehError_nonneg _ _ _) S.hB_nn)
    have hsc_nn : 0 ≤ singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have := singularFactor_pos M_even 1; positivity
    have hmain_tot : primeIterSumFull X Φ [(gridT2 β M j, gridT2 β M (j + 1))] θ ≤
        4 * (∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)),
          (1 / u₁) * (u_F ((θ - u₁) / gridZ2 β δ M j) / (θ - u₁))) + δ_k * (L_box + 1) := by
      linarith [(abs_le.mp hbox_err).2, hint_split]
    have hmul_main := mul_le_mul_of_nonneg_left (hmain_sub.trans hmain_tot) hsc_nn
    dsimp [θ, L_box] at hsum_q hmul_main hrem_regroup ⊢
    linarith
  · refine ⟨4, le_rfl, fun hβ_lt hjM => False.elim (hcond ⟨hβ_lt, hjM⟩)⟩

private lemma hex_T3_box_bound {α β β₃ δ δ_k : ℝ} {M : ℕ}
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hβ₃_le : β₃ ≤ 1 / 3)
    (hδ_pos : 0 < δ) (hδk_pos : 0 < δ_k)
    (hprops_T3 : ∀ i : ℕ, i < M → ∀ j : ℕ, j < M →
      0 < gridA3 α β₃ M i ∧ gridA3 α β₃ M i < gridB3 α β₃ M i ∧
      α ≤ gridA3 α β₃ M i ∧ gridB3 α β₃ M i ≤ β₃ ∧
      0 < gridC3 α β₃ M i j ∧ gridC3 α β₃ M i j < gridD3 α β₃ M i j ∧
      gridA3 α β₃ M i ≤ gridC3 α β₃ M i j ∧ gridD3 α β₃ M i j ≤ (1 - gridA3 α β₃ M i) / 2 ∧
      min α (1 / 4) ≤ gridZ3 α β₃ δ M i j ∧ gridZ3 α β₃ δ M i j ≤ gridC3 α β₃ M i j ∧
      gridZ3 α β₃ δ M i j + δ ≤ 1 - δ - gridB3 α β₃ M i - gridD3 α β₃ M i j)
    (i j : ℕ) :
    ∃ X_u3 : ℕ, 4 ≤ X_u3 ∧
      (i < M → j < M → ∀ (X M_even : ℕ) (S : ShiftedPrimeSetup X M_even), X_u3 ≤ X →
        (∑ q₁ ∈ (primeBin X (gridA3 α β₃ M i) (gridB3 α β₃ M i)).filter (fun p => ¬ p ∣ M_even),
          ∑ q₂ ∈ (primeBin X (gridC3 α β₃ M i j) (gridD3 α β₃ M i j)).filter (fun p => ¬ p ∣ M_even ∧ q₁ < p),
            sieveCount ((S.cand.image S.shift).filter (fun n => (q₁ * q₂) ∣ n)) (fun _ => (1 : ℝ))
              (siftPrimes (M_even * q₁) 1 ((X : ℝ) ^ gridZ3 α β₃ δ M i j))) ≤
        (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
          (4 * (∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
            ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
              (1 / u₂) * (u_F (((1 - δ) - u₁ - u₂) / gridZ3 α β₃ δ M i j) / ((1 - δ) - u₁ - u₂))) +
            δ_k * ((Real.log (1 / α) + 3) ^ 2 + 1)) +
        ∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 - δ)⌋₊, ((k.divisors.card : ℝ) ^ 2) * (ehError X S.a_fn k + S.B_err)) := by
  set θ : ℝ := 1 - δ
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  set z_min : ℝ := min α (min β (1 / 4))
  have hz_min_pos : 0 < z_min := lt_min hα_pos (lt_min hβ_pos (by norm_num))
  set L_box : ℝ := (Real.log (1 / α) + 3) ^ 2
  by_cases hcond : i < M ∧ j < M
  · rcases hcond with ⟨hiM, hjM⟩
    obtain ⟨ha_pos, hab_lt, ha_ge, hb_le, hc_pos, hcd_lt, hc_ge, hd_le, hz_ge, hz_le_c, hz_rem⟩ :=
      hprops_T3 i hiM j hjM
    have hz_lo : z_min ≤ gridZ3 α β₃ δ M i j :=
      (le_min (min_le_left α _) ((min_le_right α _).trans (min_le_right β (1 / 4)))).trans hz_ge
    have hz_hi : gridZ3 α β₃ δ M i j ≤ 1 := hz_le_c.trans (hcd_lt.le.trans (hd_le.trans (by linarith)))
    have hz_pos : 0 < gridZ3 α β₃ δ M i j := lt_of_lt_of_le hz_min_pos hz_lo
    obtain ⟨X₁, hX₁4, h_ub⟩ := sublattice_bjs_upper hz_min_pos hz_lo hz_hi hθ1 hδ_pos hδk_pos
    let boxes := [(gridA3 α β₃ M i, gridB3 α β₃ M i), (gridC3 α β₃ M i j, gridD3 α β₃ M i j)]
    let Φ : ℝ → ℝ := fun r => 4 * u_F (r / gridZ3 α β₃ δ M i j) / r + δ_k
    have hΦ_cont : ContinuousOn Φ (Set.Icc (θ - (boxes.map Prod.snd).sum) (θ - (boxes.map Prod.fst).sum)) := by
      refine (ContinuousOn.div (continuousOn_const.mul
        (u_F_continuousOn.comp (continuousOn_id.div_const _) ?_)) continuousOn_id ?_).add continuousOn_const
      · intro r hr; simp only [boxes, List.map, List.sum_cons, List.sum_nil, add_zero] at hr
        change 0 < r / gridZ3 α β₃ δ M i j; exact div_pos (by dsimp [θ] at hr; linarith [hr.1]) hz_pos
      · intro r hr; simp only [boxes, List.map, List.sum_cons, List.sum_nil, add_zero] at hr
        change r ≠ 0; dsimp [θ] at hr; linarith [hr.1]
    have hboxes : ∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2 := by
      intro ab hab; simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl
      · exact ⟨ha_pos, hab_lt⟩
      · exact ⟨hc_pos, hcd_lt⟩
    obtain ⟨X₂, h_box⟩ := prime_reciprocal_box_integral_weighted boxes θ θ hboxes hΦ_cont 0 δ_k hδk_pos
    set δ_S : ℝ := min (1 / 8) (δ_k * z_min / 64)
    have hδS_pos : 0 < δ_S := lt_min (by norm_num) (by positivity)
    set X₃ : ℕ := max 4 (Nat.ceil ((1 / δ_S + 3) ^ (α⁻¹)))
    refine ⟨max X₁ (max X₂ X₃), le_trans hX₁4 (le_max_left _ _), fun _ _ X M_even S hX => ?_⟩
    have hX_1 : X₁ ≤ X := (le_max_left _ _).trans hX
    have hX_2 : X₂ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
    have hX_3 : X₃ ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
    have hX4 : 4 ≤ X := hX₁4.trans hX_1
    have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    have hXα_big : 1 / δ_S + 3 ≤ (X : ℝ) ^ α := by
      have hbase : 0 < 1 / δ_S + 3 := by positivity
      have hXge : (1 / δ_S + 3) ^ (α⁻¹) ≤ (X : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 _).trans hX_3)
      calc 1 / δ_S + 3 = ((1 / δ_S + 3) ^ (α⁻¹)) ^ α := by
            rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
        _ ≤ (X : ℝ) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hXge hα_pos.le
    set B_1 := (primeBin X (gridA3 α β₃ M i) (gridB3 α β₃ M i)).filter (fun p => ¬ p ∣ M_even)
    set B_2 : ℕ → Finset ℕ := fun q₁ =>
      (primeBin X (gridC3 α β₃ M i j) (gridD3 α β₃ M i j)).filter (fun p => ¬ p ∣ M_even ∧ q₁ < p)
    have hpt_q12 : ∀ q₁ ∈ B_1, ∀ q₂ ∈ B_2 q₁,
        sieveCount ((S.cand.image S.shift).filter (fun n => (q₁ * q₂) ∣ n)) (fun _ => (1 : ℝ))
          (siftPrimes (M_even * q₁) 1 ((X : ℝ) ^ gridZ3 α β₃ δ M i j)) ≤
        (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
          ((1 / ((q₁ : ℝ) - 1)) * ((1 / ((q₂ : ℝ) - 1)) *
            Φ (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) - Real.log (q₂ : ℝ) / Real.log (X : ℝ)))) +
        ∑ m_s ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / (q₁ * q₂)), (ehError X S.a_fn ((q₁ * q₂) * m_s) + S.B_err) := by
      intro q₁ hq₁ q₂ hq₂
      rcases Finset.mem_filter.mp hq₁ with ⟨hpb1, hndvd1⟩
      rcases Finset.mem_filter.mp hq₂ with ⟨hpb2, hndvd2, hq12_lt⟩
      rcases mem_primeBin_iff.mp hpb1 with ⟨hq₁P, hq₁_lo, hq₁_hi⟩
      rcases mem_primeBin_iff.mp hpb2 with ⟨hq₂P, hq₂_lo, _⟩
      have hlogq1 := log_div_log_mem_Ico_of_mem_primeBin (by omega) hpb1
      have hlogq2 := log_div_log_mem_Ico_of_mem_primeBin (by omega) hpb2
      have hq₁_ge_Xα : (X : ℝ) ^ α ≤ (q₁ : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hX1.le ha_ge).trans hq₁_lo
      have hq₁_gt2 : 2 < q₁ := by
        have h3R : (3 : ℝ) ≤ (q₁ : ℝ) := by linarith [hXα_big, show (0 : ℝ) < 1 / δ_S by positivity]
        have h3 : 3 ≤ q₁ := by exact_mod_cast h3R
        omega
      have hq₁_le_X : (q₁ : ℝ) ≤ (X : ℝ) :=
        hq₁_hi.le.trans (Real.rpow_le_self_of_one_le hX1.le (hb_le.trans (hβ₃_le.trans (by norm_num))))
      have hMq_le : ((M_even * q₁ : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 : ℝ) := by
        rw [Nat.cast_mul, show (X : ℝ) ^ (2 : ℝ) = (X : ℝ) * (X : ℝ) by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
        exact mul_le_mul S.hMX hq₁_le_X (Nat.cast_nonneg _) (by linarith)
      have hsf_rat := singularFactor_mul_prime_le (by have := S.hM2; omega) hq₁P hq₁_gt2 hndvd1 hδS_pos
        (by linarith [hXα_big])
      have hcop_12 : Nat.Coprime (q₁ * q₂) M_even :=
        (hq₁P.coprime_iff_not_dvd.mpr hndvd1).mul_left (hq₂P.coprime_iff_not_dvd.mpr hndvd2)
      have hesift : ∀ p ∈ siftPrimes (M_even * q₁) 1 ((X : ℝ) ^ gridZ3 α β₃ δ M i j), ¬ p ∣ q₁ * q₂ := by
        intro p hp hp12
        rcases Finset.mem_filter.mp hp with ⟨hpr, hpP, _, hpnd⟩
        rcases hpP.dvd_mul.mp hp12 with hp1 | hp2
        · have heq := (Nat.prime_dvd_prime_iff_eq hpP hq₁P).mp hp1; subst heq
          exact hpnd (by rw [mul_one]; exact dvd_mul_left p M_even)
        · have heq := (Nat.prime_dvd_prime_iff_eq hpP hq₂P).mp hp2; subst heq
          have hplt : (p : ℝ) < (X : ℝ) ^ gridZ3 α β₃ δ M i j := Nat.lt_ceil.mp (Finset.mem_range.mp hpr)
          have hpow : (X : ℝ) ^ gridZ3 α β₃ δ M i j ≤ (X : ℝ) ^ gridC3 α β₃ M i j :=
            Real.rpow_le_rpow_of_exponent_le hX1.le hz_le_c
          linarith
      have hlog_mul : Real.log ((q₁ * q₂ : ℕ) : ℝ) / Real.log (X : ℝ) =
          Real.log (q₁ : ℝ) / Real.log (X : ℝ) + Real.log (q₂ : ℝ) / Real.log (X : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hq₁P.ne_zero) (by exact_mod_cast hq₂P.ne_zero), add_div]
      have h1 := h_ub X M_even (M_even * q₁) (q₁ * q₂) S hX_1
        (Nat.mul_pos (by linarith [S.hM2]) hq₁P.pos) (dvd_mul_right M_even q₁) hMq_le hsf_rat
        (Nat.mul_pos hq₁P.pos hq₂P.pos) hcop_12 hesift
        (by rw [hlog_mul]; dsimp [θ]; linarith [hlogq1.2, hlogq2.2])
      dsimp only at h1
      have hcop_qq : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁P hq₂P).mpr (Nat.ne_of_lt hq12_lt)
      have htot_12 : ((q₁ * q₂).totient : ℝ) = ((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1) := by
        rw [Nat.totient_mul hcop_qq, Nat.cast_mul, Nat.totient_prime hq₁P, Nat.totient_prime hq₂P,
          Nat.cast_sub hq₁P.one_le, Nat.cast_sub hq₂P.one_le, Nat.cast_one]
      rw [htot_12, hlog_mul] at h1
      have hrem_eq : θ - (Real.log (q₁ : ℝ) / Real.log (X : ℝ) + Real.log (q₂ : ℝ) / Real.log (X : ℝ)) =
          θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) - Real.log (q₂ : ℝ) / Real.log (X : ℝ) := by ring
      rw [hrem_eq] at h1
      have hrw : (4 * u_F ((θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) - Real.log (q₂ : ℝ) / Real.log (X : ℝ)) /
            gridZ3 α β₃ δ M i j) /
          (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) - Real.log (q₂ : ℝ) / Real.log (X : ℝ)) + δ_k) *
          (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
          (1 / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1))) =
          (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
          ((1 / ((q₁ : ℝ) - 1)) * ((1 / ((q₂ : ℝ) - 1)) *
            Φ (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) - Real.log (q₂ : ℝ) / Real.log (X : ℝ)))) := by
        dsimp [Φ]; simp only [one_div, mul_inv]; ring
      linarith
    have hsum_12 :
        (∑ q₁ ∈ B_1, ∑ q₂ ∈ B_2 q₁,
          sieveCount ((S.cand.image S.shift).filter (fun n => (q₁ * q₂) ∣ n)) (fun _ => (1 : ℝ))
            (siftPrimes (M_even * q₁) 1 ((X : ℝ) ^ gridZ3 α β₃ δ M i j))) ≤
        (singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
          (∑ q₁ ∈ B_1, (1 / ((q₁ : ℝ) - 1)) * ∑ q₂ ∈ B_2 q₁,
            (1 / ((q₂ : ℝ) - 1)) * Φ (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) - Real.log (q₂ : ℝ) / Real.log (X : ℝ))) +
        ∑ q₁ ∈ B_1, ∑ q₂ ∈ B_2 q₁,
          ∑ m_s ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / (q₁ * q₂)), (ehError X S.a_fn ((q₁ * q₂) * m_s) + S.B_err) := by
      calc _ ≤ ∑ q₁ ∈ B_1, ∑ q₂ ∈ B_2 q₁,
            ((singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
              ((1 / ((q₁ : ℝ) - 1)) * ((1 / ((q₂ : ℝ) - 1)) *
                Φ (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) - Real.log (q₂ : ℝ) / Real.log (X : ℝ)))) +
            ∑ m_s ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / (q₁ * q₂)), (ehError X S.a_fn ((q₁ * q₂) * m_s) + S.B_err)) :=
            Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ => hpt_q12 q₁ hq₁ q₂ hq₂
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmain_sub :
        (∑ q₁ ∈ B_1, (1 / ((q₁ : ℝ) - 1)) * ∑ q₂ ∈ B_2 q₁,
          (1 / ((q₂ : ℝ) - 1)) * Φ (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) - Real.log (q₂ : ℝ) / Real.log (X : ℝ))) ≤
        primeIterSumFull X Φ boxes θ := by
      simp only [boxes, primeIterSumFull]
      have hinner_nn : ∀ q₁ ∈ primeBin X (gridA3 α β₃ M i) (gridB3 α β₃ M i),
          ∀ q₂ ∈ primeBin X (gridC3 α β₃ M i j) (gridD3 α β₃ M i j),
          0 ≤ (1 / ((q₂ : ℝ) - 1)) * Φ (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) - Real.log (q₂ : ℝ) / Real.log (X : ℝ)) := by
        intro q₁ hpb1 q₂ hpb2
        have hlogq1 := log_div_log_mem_Ico_of_mem_primeBin (by omega) hpb1
        have hlogq2 := log_div_log_mem_Ico_of_mem_primeBin (by omega) hpb2
        have hrem_pos : 0 < θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) - Real.log (q₂ : ℝ) / Real.log (X : ℝ) := by
          dsimp [θ]; linarith [hlogq1.2, hlogq2.2]
        have hp2 : (2 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast (mem_primeBin_iff.mp hpb2).1.two_le
        exact mul_nonneg (one_div_nonneg.mpr (by linarith))
          (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (u_F_nonneg (div_pos hrem_pos hz_pos))) hrem_pos.le) hδk_pos.le)
      calc _ ≤ ∑ q₁ ∈ B_1, (1 / ((q₁ : ℝ) - 1)) *
              ∑ q₂ ∈ primeBin X (gridC3 α β₃ M i j) (gridD3 α β₃ M i j),
                (1 / ((q₂ : ℝ) - 1)) * Φ (θ - Real.log (q₁ : ℝ) / Real.log (X : ℝ) - Real.log (q₂ : ℝ) / Real.log (X : ℝ)) :=
            Finset.sum_le_sum fun q₁ hq₁ => by
              have hpb1 := (Finset.mem_filter.mp hq₁).1
              have hp1 : (2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast (mem_primeBin_iff.mp hpb1).1.two_le
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q₂ hpb2 _ => hinner_nn q₁ hpb1 q₂ hpb2))
                (one_div_nonneg.mpr (by linarith))
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q₁ hpb1 _ => by
              have hp1 : (2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast (mem_primeBin_iff.mp hpb1).1.two_le
              exact mul_nonneg (one_div_nonneg.mpr (by linarith))
                (Finset.sum_nonneg fun q₂ hpb2 => hinner_nn q₁ hpb1 q₂ hpb2)
    have hbox_err := (h_box X 1 ∅ θ ⟨le_rfl, le_rfl⟩ hX_2 le_rfl (by norm_num; omega) (by simp)).1
    have hint_split : iterLogIntegral Φ boxes θ ≤
        4 * (∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
          ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
            (1 / u₂) * (u_F ((θ - u₁ - u₂) / gridZ3 α β₃ δ M i j) / (θ - u₁ - u₂))) +
        δ_k * L_box := by
      let Φ₀ : ℝ → ℝ := fun r => 4 * u_F (r / gridZ3 α β₃ δ M i j) / r
      have hΦ₀_cont : ContinuousOn Φ₀ (Set.Icc (θ - (boxes.map Prod.snd).sum) (θ - (boxes.map Prod.fst).sum)) := by
        refine ContinuousOn.div (continuousOn_const.mul
          (u_F_continuousOn.comp (continuousOn_id.div_const _) ?_)) continuousOn_id ?_
        · intro r hr; simp only [boxes, List.map, List.sum_cons, List.sum_nil, add_zero] at hr
          change 0 < r / gridZ3 α β₃ δ M i j; exact div_pos (by dsimp [θ] at hr; linarith [hr.1]) hz_pos
        · intro r hr; simp only [boxes, List.map, List.sum_cons, List.sum_nil, add_zero] at hr
          change r ≠ 0; dsimp [θ] at hr; linarith [hr.1]
      have hinner_split : ∀ u₁ ∈ Set.Icc (gridA3 α β₃ M i) (gridB3 α β₃ M i),
          iterLogIntegral Φ [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)] (θ - u₁) =
          iterLogIntegral Φ₀ [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)] (θ - u₁) +
          δ_k * iterLogIntegral (fun _ => (1 : ℝ)) [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)] (θ - u₁) := by
        intro u₁ hu₁
        simp only [iterLogIntegral]
        have hi1 : IntervalIntegrable (fun u₂ => (1 / u₂) * Φ₀ (θ - u₁ - u₂))
            volume (gridC3 α β₃ M i j) (gridD3 α β₃ M i j) := by
          refine (ContinuousOn.mul (continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_).intervalIntegrable_of_Icc hcd_lt.le
          refine hΦ₀_cont.comp (continuousOn_const.sub continuousOn_id) fun x hx => ?_
          change θ - u₁ - x ∈ Set.Icc (θ - (boxes.map Prod.snd).sum) (θ - (boxes.map Prod.fst).sum)
          simp only [boxes, List.map, List.sum_cons, List.sum_nil, add_zero]
          exact ⟨by linarith [hu₁.2, hx.2], by linarith [hu₁.1, hx.1]⟩
        have hi2 : IntervalIntegrable (fun u₂ => (1 / u₂) * δ_k)
            volume (gridC3 α β₃ M i j) (gridD3 α β₃ M i j) :=
          ((continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]).mul continuousOn_const).intervalIntegrable_of_Icc hcd_lt.le
        rw [← intervalIntegral.integral_const_mul]
        have heq1 : ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j), (1 / u₂) * Φ (θ - u₁ - u₂) =
            (∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j), (1 / u₂) * Φ₀ (θ - u₁ - u₂)) +
            (∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j), (1 / u₂) * δ_k) := by
          rw [← intervalIntegral.integral_add hi1 hi2]
          exact intervalIntegral.integral_congr fun u₂ _ => by dsimp [Φ, Φ₀]; ring
        rw [heq1]; congr 1
        exact intervalIntegral.integral_congr fun u₂ _ => by ring
      have hbox2 : ∀ ab ∈ [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)], 0 < ab.1 ∧ ab.1 < ab.2 := by
        intro ab hab; simp only [List.mem_singleton] at hab; subst hab; exact ⟨hc_pos, hcd_lt⟩
      have hconv0 := continuousOn_iterLogIntegral [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)]
        (θ - gridB3 α β₃ M i) (θ - gridA3 α β₃ M i) hbox2
        (by simpa [boxes, sub_sub, add_comm] using hΦ₀_cont)
      have hconv1 := continuousOn_iterLogIntegral (Φ := fun _ => (1 : ℝ)) [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)]
        (θ - gridB3 α β₃ M i) (θ - gridA3 α β₃ M i) hbox2 continuousOn_const
      have hi_out0 : IntervalIntegrable
          (fun u₁ => (1 / u₁) * iterLogIntegral Φ₀ [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)] (θ - u₁))
          volume (gridA3 α β₃ M i) (gridB3 α β₃ M i) :=
        ((continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]).mul
          (hconv0.comp (continuousOn_const.sub continuousOn_id) fun x hx => by
            change θ - x ∈ Set.Icc (θ - gridB3 α β₃ M i) (θ - gridA3 α β₃ M i)
            exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)).intervalIntegrable_of_Icc hab_lt.le
      have hi_out1 : IntervalIntegrable
          (fun u₁ => (1 / u₁) * (δ_k * iterLogIntegral (fun _ => (1 : ℝ)) [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)] (θ - u₁)))
          volume (gridA3 α β₃ M i) (gridB3 α β₃ M i) :=
        ((continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]).mul
          (continuousOn_const.mul (hconv1.comp (continuousOn_const.sub continuousOn_id) fun x hx => by
            change θ - x ∈ Set.Icc (θ - gridB3 α β₃ M i) (θ - gridA3 α β₃ M i)
            exact ⟨by linarith [hx.2], by linarith [hx.1]⟩))).intervalIntegrable_of_Icc hab_lt.le
      have houter_eq : iterLogIntegral Φ boxes θ =
          iterLogIntegral Φ₀ boxes θ + δ_k * iterLogIntegral (fun _ => (1 : ℝ)) boxes θ := by
        dsimp only [boxes]
        rw [iterLogIntegral, iterLogIntegral, iterLogIntegral]
        have hcongr : EqOn
            (fun u₁ => (1 / u₁) * iterLogIntegral Φ [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)] (θ - u₁))
            (fun u₁ => (1 / u₁) * iterLogIntegral Φ₀ [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)] (θ - u₁) +
              (1 / u₁) * (δ_k * iterLogIntegral (fun _ => (1 : ℝ)) [(gridC3 α β₃ M i j, gridD3 α β₃ M i j)] (θ - u₁)))
            (Set.uIcc (gridA3 α β₃ M i) (gridB3 α β₃ M i)) := by
          intro u₁ hu₁; rw [Set.uIcc_of_le hab_lt.le] at hu₁
          dsimp only; rw [hinner_split u₁ hu₁, mul_add]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hi_out0 hi_out1]
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u₁ _ => by ring
      have hfour : iterLogIntegral Φ₀ boxes θ =
          4 * (∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
            ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
              (1 / u₂) * (u_F ((θ - u₁ - u₂) / gridZ3 α β₃ δ M i j) / (θ - u₁ - u₂))) := by
        simp only [boxes, iterLogIntegral, Φ₀]
        have hin : ∀ u₁ : ℝ,
            ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
              (1 / u₂) * (4 * u_F ((θ - u₁ - u₂) / gridZ3 α β₃ δ M i j) / (θ - u₁ - u₂)) =
            4 * ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
              (1 / u₂) * (u_F ((θ - u₁ - u₂) / gridZ3 α β₃ δ M i j) / (θ - u₁ - u₂)) := fun u₁ => by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun u₂ _ => by ring
        simp_rw [hin]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u₁ _ => by ring
      have hone_le : iterLogIntegral (fun _ => (1 : ℝ)) boxes θ ≤ L_box := by
        rw [iterLogIntegral_const_one]
        simp only [boxes, List.map, List.prod_cons, List.prod_nil, mul_one]
        have hlog_bd : ∀ a b : ℝ, α ≤ a → a < b → b ≤ 1 → ∫ x in a..b, (1 : ℝ) / x ≤ Real.log (1 / α) + 3 := by
          intro a b ha_lo hab_l hb1
          have ha_p : 0 < a := lt_of_lt_of_le hα_pos ha_lo
          have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt Real.log ((1 : ℝ) / x) x := by
            intro x hx; rw [Set.uIcc_of_le hab_l.le] at hx
            simpa [one_div] using Real.hasDerivAt_log (by linarith [hx.1] : x ≠ 0)
          have hi_inv : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / x) volume a b :=
            (continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]).intervalIntegrable_of_Icc hab_l.le
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi_inv,
            ← Real.log_div (lt_trans ha_p hab_l).ne' ha_p.ne']
          have hle := Real.log_le_log (div_pos (lt_trans ha_p hab_l) ha_p)
            (div_le_div₀ zero_le_one hb1 hα_pos ha_lo)
          linarith
        have h1 := hlog_bd _ _ ha_ge hab_lt (hb_le.trans (hβ₃_le.trans (by norm_num)))
        have h2 := hlog_bd _ _ (ha_ge.trans hc_ge) hcd_lt (hd_le.trans (by linarith))
        have hnn1 : 0 ≤ ∫ x in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 : ℝ) / x :=
          intervalIntegral.integral_nonneg hab_lt.le fun x hx => one_div_nonneg.mpr (lt_of_lt_of_le ha_pos hx.1).le
        have hnn2 : 0 ≤ ∫ x in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j), (1 : ℝ) / x :=
          intervalIntegral.integral_nonneg hcd_lt.le fun x hx => one_div_nonneg.mpr (lt_of_lt_of_le hc_pos hx.1).le
        dsimp [L_box]; rw [sq]; exact mul_le_mul h1 h2 hnn2 (by linarith)
      rw [houter_eq, hfour]
      linarith [mul_le_mul_of_nonneg_left hone_le hδk_pos.le]
    have hrem_regroup :
        (∑ q₁ ∈ B_1, ∑ q₂ ∈ B_2 q₁,
          ∑ m_s ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / (q₁ * q₂)), (ehError X S.a_fn ((q₁ * q₂) * m_s) + S.B_err)) ≤
        ∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 2) * (ehError X S.a_fn k + S.B_err) := by
      let H : ℕ → ℝ := fun k => ehError X S.a_fn k + S.B_err
      have hH_nn : ∀ k, 0 ≤ H k := fun _ => add_nonneg (ehError_nonneg _ _ _) S.hB_nn
      have hstep_in : ∀ q₁ ∈ B_1,
          ∑ q₂ ∈ B_2 q₁, ∑ m_s ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / (q₁ * q₂)), H ((q₁ * q₂) * m_s) ≤
          ∑ r ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / q₁), ((r.divisors.card : ℝ) ^ 1) * H (q₁ * r) := by
        intro q₁ _
        have hrew : ∑ q₂ ∈ B_2 q₁, ∑ m_s ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / (q₁ * q₂)), H ((q₁ * q₂) * m_s) =
            ∑ q₂ ∈ B_2 q₁, ∑ m_s ∈ Finset.Icc 1 ((⌊(X : ℝ) ^ θ⌋₊ / q₁) / q₂),
              ((m_s.divisors.card : ℝ) ^ 0) * (fun r => H (q₁ * r)) (q₂ * m_s) :=
          Finset.sum_congr rfl fun q₂ _ => by
            rw [Nat.div_div_eq_div_mul]
            exact Finset.sum_congr rfl fun m_s _ => by simp [mul_assoc]
        rw [hrew]
        exact divisor_regroup_step (⌊(X : ℝ) ^ θ⌋₊ / q₁) 0 (B_2 q₁) (fun r => H (q₁ * r))
          (fun q₂ hq₂ => (mem_primeBin_iff.mp (Finset.mem_filter.mp hq₂).1).1.one_le)
          (fun r => hH_nn (q₁ * r))
      calc _ ≤ ∑ q₁ ∈ B_1, ∑ r ∈ Finset.Icc 1 (⌊(X : ℝ) ^ θ⌋₊ / q₁), ((r.divisors.card : ℝ) ^ 1) * H (q₁ * r) :=
            Finset.sum_le_sum hstep_in
        _ ≤ ∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 2) * H k :=
            divisor_regroup_step ⌊(X : ℝ) ^ θ⌋₊ 1 B_1 H
              (fun q₁ hq₁ => (mem_primeBin_iff.mp (Finset.mem_filter.mp hq₁).1).1.one_le) hH_nn
    have hsc_nn : 0 ≤ singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have := singularFactor_pos M_even 1; positivity
    have hmain_tot : primeIterSumFull X Φ boxes θ ≤
        4 * (∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
          ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
            (1 / u₂) * (u_F ((θ - u₁ - u₂) / gridZ3 α β₃ δ M i j) / (θ - u₁ - u₂))) +
        δ_k * (L_box + 1) := by
      linarith [(abs_le.mp hbox_err).2, hint_split]
    have hmul_main := mul_le_mul_of_nonneg_left (hmain_sub.trans hmain_tot) hsc_nn
    dsimp [θ, L_box] at hsum_12 hmul_main hrem_regroup ⊢
    linarith
  · refine ⟨4, le_rfl, fun hiM hjM => False.elim (hcond ⟨hiM, hjM⟩)⟩

/-- Combinatorial 5-way prime-factorization pigeonhole decomposition on the rough sifted image `I_sift`:
every `X^α`-rough element `m ∈ I_sift` is either prime / good `q₁ * q₂` (`q₁ ≤ q₂^ε`), non-squarefree,
small (`< X^{1 - δ_m}`), covered by a `T₂` prime bin (`q₁ ∈ [X^β, X^{1/2})`), or covered by a `T₃`
prime-pair box (`q₁ ∈ [X^α, X^{\min(β, 1/3)})`, `q₂ ∈ (q₁, (X/q₁)^{1/2})`). -/
private lemma shifted_pigeonhole_card_le
    {X M_even M : ℕ} (S : ShiftedPrimeSetup X M_even)
    {ε δ_m α β δ : ℝ}
    (hX4 : 4 ≤ X) (hM1 : 1 ≤ M)
    (hexp_suff : ∀ (X q₁ q₂ : ℕ), 2 ≤ X → 1 ≤ q₁ → q₁ ≤ q₂ →
      (X : ℝ) ^ (1 - δ_m) ≤ ((q₁ * q₂ : ℕ) : ℝ) → (q₁ : ℝ) < (X : ℝ) ^ β →
      (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε) :
    let β₃ : ℝ := min β (1 / 3)
    let I : Finset ℕ := S.cand.image S.shift
    let I_sift : Finset ℕ := I.filter (fun m => ∀ p ∈ siftPrimes M_even 1 ((X : ℝ) ^ α), ¬ p ∣ m)
    let Good_I : Finset ℕ := I.filter (fun m =>
      m.Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ m = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε)
    let Bad_nsq : Finset ℕ := I_sift.filter (fun m => ¬ Squarefree m)
    let Bad_sm : Finset ℕ := I_sift.filter (fun m => (m : ℝ) < (X : ℝ) ^ (1 - δ_m))
    let Bad_T2_j : ℕ → Finset ℕ := fun j =>
      ((primeBin X (gridT2 β M j) (gridT2 β M (j + 1))).filter (fun p => ¬ p ∣ M_even)).biUnion
        (fun q₁ => (I.filter (fun m => q₁ ∣ m)).filter
          (fun m => ∀ p ∈ siftPrimes M_even 1 ((X : ℝ) ^ gridZ2 β δ M j), ¬ p ∣ m))
    let Bad_T2 : Finset ℕ := if β < 1 / 2 then (Finset.range M).biUnion Bad_T2_j else ∅
    let Bad_T3_ij : ℕ → ℕ → Finset ℕ := fun i j =>
      ((primeBin X (gridA3 α β₃ M i) (gridB3 α β₃ M i)).filter (fun p => ¬ p ∣ M_even)).biUnion
        (fun q₁ => ((primeBin X (gridC3 α β₃ M i j) (gridD3 α β₃ M i j)).filter (fun p => ¬ p ∣ M_even ∧ q₁ < p)).biUnion
          (fun q₂ => (I.filter (fun m => (q₁ * q₂) ∣ m)).filter
            (fun m => ∀ p ∈ siftPrimes (M_even * q₁) 1 ((X : ℝ) ^ gridZ3 α β₃ δ M i j), ¬ p ∣ m)))
    let Bad_T3 : Finset ℕ := (Finset.range M).biUnion (fun i => (Finset.range M).biUnion (fun j => Bad_T3_ij i j))
    (I_sift.card : ℝ) ≤
      (Good_I.card : ℝ) + (Bad_nsq.card : ℝ) + (Bad_sm.card : ℝ) + (Bad_T2.card : ℝ) + (Bad_T3.card : ℝ) := by
  intro β₃ I I_sift Good_I Bad_nsq Bad_sm Bad_T2_j Bad_T2 Bad_T3_ij Bad_T3
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have he4 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h4X : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (he4.trans h4X))
  have hlogX : 0 < Real.log (X : ℝ) := lt_of_lt_of_le zero_lt_one hlogX1
  have hrough_sift : ∀ m ∈ I_sift, ∀ p : ℕ, p.Prime → p ∣ m → (X : ℝ) ^ α ≤ (p : ℝ) := by
    intro m hm p hpP hpm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hsift⟩
    rcases Finset.mem_image.mp hmI with ⟨r, hrC, rfl⟩
    obtain ⟨_, _, hcop_mM⟩ := S.hshift_bounds r hrC
    have hpndvd : ¬ p ∣ M_even * 1 := fun hd => by
      rw [mul_one] at hd
      exact hpP.not_dvd_one (hcop_mM.gcd_eq_one ▸ Nat.dvd_gcd hpm hd)
    have hp2 : 2 < p := by
      rcases eq_or_lt_of_le hpP.two_le with rfl | hgt
      · exfalso; apply hpndvd; rw [mul_one]; exact even_iff_two_dvd.mp S.hEven
      · exact hgt
    by_contra hlt; push Not at hlt
    exact hsift p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt), hpP, hp2, hpndvd⟩) hpm
  have hcover : I_sift ⊆ Good_I ∪ (Bad_nsq ∪ (Bad_sm ∪ (Bad_T2 ∪ Bad_T3))) := by
    intro m hm
    have hmI : m ∈ I := (Finset.mem_filter.mp hm).1
    rcases Finset.mem_image.mp hmI with ⟨p_src, hp_src, hm_eq⟩
    obtain ⟨hm2, hmX, hcop_mM⟩ := hm_eq ▸ S.hshift_bounds p_src hp_src
    by_cases hsq : Squarefree m
    · by_cases hsm : (m : ℝ) < (X : ℝ) ^ (1 - δ_m)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hsm⟩)))
      · push Not at hsm
        set q₁ : ℕ := m.minFac
        have hq₁P : q₁.Prime := Nat.minFac_prime (by omega)
        have hq₁_dvd : q₁ ∣ m := Nat.minFac_dvd m
        have hq₁_lo : (X : ℝ) ^ α ≤ (q₁ : ℝ) := hrough_sift m hm q₁ hq₁P hq₁_dvd
        have hq₁_ndvd : ¬ q₁ ∣ M_even := fun hd =>
          hq₁P.not_dvd_one (hcop_mM.gcd_eq_one ▸ Nat.dvd_gcd hq₁_dvd hd)
        by_cases hmq1 : m = q₁
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, Or.inl (hmq1 ▸ hq₁P)⟩)
        · set m' : ℕ := m / q₁
          have hm_fac : q₁ * m' = m := Nat.mul_div_cancel' hq₁_dvd
          have hm'2 : 2 ≤ m' := by
            rcases h : m' with _ | _ | k
            · exfalso; rw [h, mul_zero] at hm_fac; omega
            · exfalso; simp only [h, zero_add, mul_one] at hm_fac; exact hmq1 hm_fac.symm
            · exact Nat.le_add_left 2 k
          have hsq' : Squarefree m' := hm_fac ▸ hsq |>.of_mul_right
          have hnq1_m' : ¬ q₁ ∣ m' := fun hd => by
            rcases hd with ⟨k, hk⟩
            have hqq : q₁ * q₁ ∣ m := ⟨k, by rw [← hm_fac, hk, mul_assoc]⟩
            exact hq₁P.not_isUnit (hsq q₁ hqq)
          set q₂ : ℕ := m'.minFac
          have hq₂P : q₂.Prime := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le one_lt_two hm'2))
          have hq₂_dvd' : q₂ ∣ m' := Nat.minFac_dvd m'
          have hq₂_dvd : q₂ ∣ m := dvd_trans hq₂_dvd' ⟨q₁, by rw [← hm_fac, mul_comm]⟩
          have hq₁₂_le : q₁ ≤ q₂ := Nat.minFac_le_of_dvd hq₂P.two_le hq₂_dvd
          have hq₁₂_lt : q₁ < q₂ := lt_of_le_of_ne hq₁₂_le fun heq => hnq1_m' (heq ▸ hq₂_dvd')
          have hq₂_ndvd : ¬ q₂ ∣ M_even := fun hd =>
            hq₂P.not_dvd_one (hcop_mM.gcd_eq_one ▸ Nat.dvd_gcd hq₂_dvd hd)
          have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁P.pos
          have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂P.pos
          have hq₁_lt_half : (q₁ : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) := by
            have hsq_lt : q₁ * q₁ < X :=
              calc q₁ * q₁ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_left hq₁₂_lt hq₁P.pos
                _ ≤ q₁ * m' := Nat.mul_le_mul_left q₁ (Nat.le_of_dvd (Nat.lt_of_lt_of_le zero_lt_two hm'2) hq₂_dvd')
                _ = m := hm_fac
                _ ≤ X := hmX
            by_contra hge; push Not at hge
            have hmul : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (q₁ : ℝ) * (q₁ : ℝ) :=
              mul_le_mul hge hge (by positivity) (by positivity)
            rw [← Real.rpow_add hXpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
            have hcast : (q₁ : ℝ) * (q₁ : ℝ) < (X : ℝ) := by
              have hR : ((q₁ * q₁ : ℕ) : ℝ) < (X : ℝ) := by exact_mod_cast hsq_lt
              simpa [Nat.cast_mul] using hR
            linarith
          have hmem_T2_of_ge : (X : ℝ) ^ β ≤ (q₁ : ℝ) → m ∈ Bad_T2 := by
            intro hq₁_β
            have hβ_lt : β < 1 / 2 := by
              by_contra hge; push Not at hge
              have := Real.rpow_le_rpow_of_exponent_le hX1.le hge
              linarith
            have hlog_lo : β ≤ Real.log (q₁ : ℝ) / Real.log (X : ℝ) := by
              rw [le_div_iff₀ hlogX, ← Real.log_rpow hXpos β]
              exact Real.log_le_log (Real.rpow_pos_of_pos hXpos β) hq₁_β
            have hlog_hi : Real.log (q₁ : ℝ) / Real.log (X : ℝ) < 1 / 2 := by
              rw [div_lt_iff₀ hlogX, ← Real.log_rpow hXpos (1 / 2)]
              exact Real.log_lt_log (by exact_mod_cast hq₁P.pos) hq₁_lt_half
            obtain ⟨j, hjM, hj_lo, hj_hi⟩ := exists_bin_index_of_mem_Ico hM1 hlog_lo hlog_hi
            have hpb_j : q₁ ∈ primeBin X (gridT2 β M j) (gridT2 β M (j + 1)) := by
              rw [mem_primeBin_iff]
              refine ⟨hq₁P, ?_, ?_⟩
              · calc (X : ℝ) ^ gridT2 β M j
                    ≤ (X : ℝ) ^ (Real.log (q₁ : ℝ) / Real.log (X : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_le hX1.le hj_lo
                  _ = (q₁ : ℝ) := by
                      rw [Real.rpow_def_of_pos hXpos, mul_comm (Real.log (X : ℝ)),
                        div_mul_cancel₀ _ hlogX.ne', Real.exp_log (by exact_mod_cast hq₁P.pos)]
              · calc (q₁ : ℝ) = (X : ℝ) ^ (Real.log (q₁ : ℝ) / Real.log (X : ℝ)) := by
                      rw [Real.rpow_def_of_pos hXpos, mul_comm (Real.log (X : ℝ)),
                        div_mul_cancel₀ _ hlogX.ne', Real.exp_log (by exact_mod_cast hq₁P.pos)]
                  _ < (X : ℝ) ^ gridT2 β M (j + 1) :=
                      Real.rpow_lt_rpow_of_exponent_lt hX1 hj_hi
            have hz_le_t : gridZ2 β δ M j ≤ gridT2 β M j := by unfold gridZ2; exact min_le_left _ _
            have hsift_j : ∀ p ∈ siftPrimes M_even 1 ((X : ℝ) ^ gridZ2 β δ M j), ¬ p ∣ m := by
              intro p hp hpm
              have hpP := (Finset.mem_filter.mp hp).2.1
              have hplt : (p : ℝ) < (X : ℝ) ^ gridZ2 β δ M j :=
                Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
              have hq1_le_p : (q₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.minFac_le_of_dvd hpP.two_le hpm
              have hpow : (X : ℝ) ^ gridZ2 β δ M j ≤ (X : ℝ) ^ gridT2 β M j :=
                Real.rpow_le_rpow_of_exponent_le hX1.le hz_le_t
              have ht_le_q : (X : ℝ) ^ gridT2 β M j ≤ (q₁ : ℝ) := (mem_primeBin_iff.mp hpb_j).2.1
              linarith
            dsimp only [Bad_T2]; simp only [hβ_lt, ↓reduceIte]
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjM,
              Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_filter.mpr ⟨hpb_j, hq₁_ndvd⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmI, hq₁_dvd⟩, hsift_j⟩⟩⟩
          by_cases hm'q2 : m' = q₂
          · rcases lt_or_ge (q₁ : ℝ) ((X : ℝ) ^ β) with hq₁_lt_β | hq₁_ge_β
            · have hm_prod : m = q₁ * q₂ := by rw [← hm'q2, hm_fac]
              have hgood := hexp_suff X q₁ q₂ (by omega) hq₁P.one_le hq₁₂_lt.le
                (by rwa [← hm_prod]) hq₁_lt_β
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, Or.inr ⟨q₁, q₂, hq₁P, hq₂P, hm_prod, hgood⟩⟩)
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_union_left _ (hmem_T2_of_ge hq₁_ge_β))))
          · rcases lt_or_ge (q₁ : ℝ) ((X : ℝ) ^ β) with hq₁_lt_β | hq₁_ge_β
            · set m'' : ℕ := m' / q₂
              have hm'_fac : q₂ * m'' = m' := Nat.mul_div_cancel' hq₂_dvd'
              have hm''2 : 2 ≤ m'' := by
                rcases h : m'' with _ | _ | k
                · exfalso; rw [h, mul_zero] at hm'_fac; omega
                · exfalso; simp only [h, zero_add, mul_one] at hm'_fac; exact hm'q2 hm'_fac.symm
                · exact Nat.le_add_left 2 k
              have hnq2_m'' : ¬ q₂ ∣ m'' := fun hd => by
                rcases hd with ⟨k, hk⟩
                have hqq : q₂ * q₂ ∣ m' := ⟨k, by rw [← hm'_fac, hk, mul_assoc]⟩
                exact hq₂P.not_isUnit (hsq' q₂ hqq)
              set q₃ : ℕ := m''.minFac
              have hq₃P : q₃.Prime := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le one_lt_two hm''2))
              have hq₃_dvd'' : q₃ ∣ m'' := Nat.minFac_dvd m''
              have hq₃_dvd' : q₃ ∣ m' := dvd_trans hq₃_dvd'' ⟨q₂, by rw [← hm'_fac, mul_comm]⟩
              have hq₂₃_lt : q₂ < q₃ := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq₃P.two_le hq₃_dvd')
                fun heq => hnq2_m'' (heq ▸ hq₃_dvd'')
              have hprod3_lt : q₁ * (q₂ * q₂) < X :=
                calc q₁ * (q₂ * q₂) < q₁ * (q₂ * q₃) :=
                      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hq₂₃_lt hq₂P.pos) hq₁P.pos
                  _ ≤ q₁ * (q₂ * m'') :=
                      Nat.mul_le_mul_left q₁ (Nat.mul_le_mul_left q₂
                        (Nat.le_of_dvd (Nat.lt_of_lt_of_le zero_lt_two hm''2) hq₃_dvd''))
                  _ = m := by rw [hm'_fac, hm_fac]
                  _ ≤ X := hmX
              have hcube_lt : q₁ * (q₁ * q₁) < X :=
                (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hq₁₂_lt hq₁₂_lt) hq₁P.pos).trans hprod3_lt
              have hu₁_lo : α ≤ Real.log (q₁ : ℝ) / Real.log (X : ℝ) := by
                rw [le_div_iff₀ hlogX, ← Real.log_rpow hXpos α]
                exact Real.log_le_log (Real.rpow_pos_of_pos hXpos α) hq₁_lo
              have hu₁_lt_3 : Real.log (q₁ : ℝ) / Real.log (X : ℝ) < 1 / 3 := by
                rw [div_lt_iff₀ hlogX]
                have hcast : ((q₁ : ℝ) ^ 3) < (X : ℝ) := by
                  have hR : ((q₁ * (q₁ * q₁) : ℕ) : ℝ) < (X : ℝ) := by exact_mod_cast hcube_lt
                  simpa [pow_succ, mul_comm, mul_left_comm] using hR
                have hlog3 := Real.log_lt_log (pow_pos hq₁_pos 3) hcast
                rw [Real.log_pow] at hlog3; push_cast at hlog3; linarith
              have hu₁_lt_β : Real.log (q₁ : ℝ) / Real.log (X : ℝ) < β := by
                rw [div_lt_iff₀ hlogX, ← Real.log_rpow hXpos β]
                exact Real.log_lt_log (by exact_mod_cast hq₁P.pos) hq₁_lt_β
              have hu₁_lt_β₃ : Real.log (q₁ : ℝ) / Real.log (X : ℝ) < β₃ := lt_min hu₁_lt_β hu₁_lt_3
              obtain ⟨i, hiM, hi_lo, hi_hi⟩ := exists_bin_index_of_mem_Ico hM1 hu₁_lo hu₁_lt_β₃
              have hpb_i : q₁ ∈ primeBin X (gridA3 α β₃ M i) (gridB3 α β₃ M i) := by
                rw [mem_primeBin_iff]
                refine ⟨hq₁P, ?_, ?_⟩
                · calc (X : ℝ) ^ gridA3 α β₃ M i
                      ≤ (X : ℝ) ^ (Real.log (q₁ : ℝ) / Real.log (X : ℝ)) :=
                        Real.rpow_le_rpow_of_exponent_le hX1.le hi_lo
                    _ = (q₁ : ℝ) := by
                        rw [Real.rpow_def_of_pos hXpos, mul_comm (Real.log (X : ℝ)),
                          div_mul_cancel₀ _ hlogX.ne', Real.exp_log (by exact_mod_cast hq₁P.pos)]
                · calc (q₁ : ℝ) = (X : ℝ) ^ (Real.log (q₁ : ℝ) / Real.log (X : ℝ)) := by
                        rw [Real.rpow_def_of_pos hXpos, mul_comm (Real.log (X : ℝ)),
                          div_mul_cancel₀ _ hlogX.ne', Real.exp_log (by exact_mod_cast hq₁P.pos)]
                    _ < (X : ℝ) ^ gridB3 α β₃ M i :=
                        Real.rpow_lt_rpow_of_exponent_lt hX1 hi_hi
              have hu₂_lo : gridA3 α β₃ M i ≤ Real.log (q₂ : ℝ) / Real.log (X : ℝ) := by
                have hlt_q : Real.log (q₁ : ℝ) / Real.log (X : ℝ) < Real.log (q₂ : ℝ) / Real.log (X : ℝ) :=
                  div_lt_div_of_pos_right (Real.log_lt_log (by exact_mod_cast hq₁P.pos) (by exact_mod_cast hq₁₂_lt)) hlogX
                exact hi_lo.trans hlt_q.le
              have hu₂_hi : Real.log (q₂ : ℝ) / Real.log (X : ℝ) < (1 - gridA3 α β₃ M i) / 2 := by
                have hcast : (q₁ : ℝ) * (q₂ : ℝ) ^ 2 < (X : ℝ) := by
                  have hR : ((q₁ * (q₂ * q₂) : ℕ) : ℝ) < (X : ℝ) := by exact_mod_cast hprod3_lt
                  simpa [sq, Nat.cast_mul] using hR
                have hlog_p := Real.log_lt_log (mul_pos hq₁_pos (pow_pos hq₂_pos 2)) hcast
                rw [Real.log_mul hq₁_pos.ne' (pow_pos hq₂_pos 2).ne', Real.log_pow] at hlog_p
                push_cast at hlog_p
                have hdiv_p : Real.log (q₁ : ℝ) / Real.log (X : ℝ) +
                    2 * (Real.log (q₂ : ℝ) / Real.log (X : ℝ)) < 1 := by
                  rw [show Real.log (q₁ : ℝ) / Real.log (X : ℝ) + 2 * (Real.log (q₂ : ℝ) / Real.log (X : ℝ)) =
                    (Real.log (q₁ : ℝ) + 2 * Real.log (q₂ : ℝ)) / Real.log (X : ℝ) by ring,
                    div_lt_one hlogX]
                  exact hlog_p
                dsimp [gridA3]; linarith [hi_lo]
              obtain ⟨j, hjM, hj_lo, hj_hi⟩ := exists_bin_index_of_mem_Ico hM1 hu₂_lo hu₂_hi
              have hpb_ij : q₂ ∈ primeBin X (gridC3 α β₃ M i j) (gridD3 α β₃ M i j) := by
                rw [mem_primeBin_iff]
                refine ⟨hq₂P, ?_, ?_⟩
                · calc (X : ℝ) ^ gridC3 α β₃ M i j
                      ≤ (X : ℝ) ^ (Real.log (q₂ : ℝ) / Real.log (X : ℝ)) :=
                        Real.rpow_le_rpow_of_exponent_le hX1.le hj_lo
                    _ = (q₂ : ℝ) := by
                        rw [Real.rpow_def_of_pos hXpos, mul_comm (Real.log (X : ℝ)),
                          div_mul_cancel₀ _ hlogX.ne', Real.exp_log (by exact_mod_cast hq₂P.pos)]
                · calc (q₂ : ℝ) = (X : ℝ) ^ (Real.log (q₂ : ℝ) / Real.log (X : ℝ)) := by
                        rw [Real.rpow_def_of_pos hXpos, mul_comm (Real.log (X : ℝ)),
                          div_mul_cancel₀ _ hlogX.ne', Real.exp_log (by exact_mod_cast hq₂P.pos)]
                    _ < (X : ℝ) ^ gridD3 α β₃ M i j :=
                        Real.rpow_lt_rpow_of_exponent_lt hX1 hj_hi
              have hz_le_c : gridZ3 α β₃ δ M i j ≤ gridC3 α β₃ M i j := by unfold gridZ3; exact min_le_left _ _
              have hsift_ij : ∀ p ∈ siftPrimes (M_even * q₁) 1 ((X : ℝ) ^ gridZ3 α β₃ δ M i j), ¬ p ∣ m := by
                intro p hp hpm
                rcases Finset.mem_filter.mp hp with ⟨hpr, hpP, _, hpnd⟩
                rw [← hm_fac] at hpm
                rcases hpP.dvd_mul.mp hpm with hp1 | hpm'
                · have heq := (Nat.prime_dvd_prime_iff_eq hpP hq₁P).mp hp1
                  rw [heq] at hpnd
                  exact hpnd (by rw [mul_one]; exact dvd_mul_left q₁ M_even)
                · have hq2_le_p : (q₂ : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.minFac_le_of_dvd hpP.two_le hpm'
                  have hplt : (p : ℝ) < (X : ℝ) ^ gridZ3 α β₃ δ M i j := Nat.lt_ceil.mp (Finset.mem_range.mp hpr)
                  have hpow : (X : ℝ) ^ gridZ3 α β₃ δ M i j ≤ (X : ℝ) ^ gridC3 α β₃ M i j :=
                    Real.rpow_le_rpow_of_exponent_le hX1.le hz_le_c
                  have hc_le_q : (X : ℝ) ^ gridC3 α β₃ M i j ≤ (q₂ : ℝ) := (mem_primeBin_iff.mp hpb_ij).2.1
                  linarith
              have hdvd12 : (q₁ * q₂) ∣ m := ⟨m'', by rw [mul_assoc, hm'_fac, hm_fac]⟩
              refine Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_union_right _ ?_)))
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hiM,
                Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjM,
                  Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_filter.mpr ⟨hpb_i, hq₁_ndvd⟩,
                    Finset.mem_biUnion.mpr ⟨q₂, Finset.mem_filter.mpr ⟨hpb_ij, hq₂_ndvd, hq₁₂_lt⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmI, hdvd12⟩, hsift_ij⟩⟩⟩⟩⟩
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_union_left _ (hmem_T2_of_ge hq₁_ge_β))))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hsq⟩))
  have hnat : I_sift.card ≤ Good_I.card + (Bad_nsq.card + (Bad_sm.card + (Bad_T2.card + Bad_T3.card))) :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _))
  have hR : (I_sift.card : ℝ) ≤
      (Good_I.card : ℝ) + ((Bad_nsq.card : ℝ) + ((Bad_sm.card : ℝ) + ((Bad_T2.card : ℝ) + (Bad_T3.card : ℝ)))) := by
    exact_mod_cast hnat
  linarith

/-- **Master Unified Theorem**: Under `StandardElliottHalberstam`, any family of `ShiftedPrimeSetup`s
with `B_err ≤ C_bd * (1 + log X)` achieves the sharp Dickman `(2 * dickmanRho (1 / ε) - η)`
asymptotic lower bound for representations `m = q` (prime) or `m = q₁ * q₂` with `q₁ ≤ q₂ ^ ε`. -/
theorem eh_unified_one_plus_eps_asymptotic
    (hEH : StandardElliottHalberstam) {ε η C_bd : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hCbd : 0 < C_bd) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ (X M_even : ℕ) (S : ShiftedPrimeSetup X M_even),
      X₀ ≤ X → S.B_err ≤ C_bd * (1 + Real.log (X : ℝ)) →
      (2 * dickmanRho (1 / ε) - η) * (2 * singularFactor M_even 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
        ((((S.cand).filter (fun p =>
            (S.shift p).Prime ∨ ∃ q₁ q₂ : ℕ,
              q₁.Prime ∧ q₂.Prime ∧ S.shift p = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε)).card : ℕ) : ℝ) := by
  -- 1. Select `(δ_m, α, β)` and grid `(δ, M)`
  obtain ⟨δ_m, α, β, hδm_pos, _, hα_pos, hβ_pos, hβ_half, hαβ_lt, hexp_suff, hρ_diff⟩ :=
    exists_sieve_exponents_for_eps hε (hη := show 0 < η / 4 by positivity)
  set β₃ : ℝ := min β (1 / 3)
  have hβ₃_le : β₃ ≤ 1 / 3 := min_le_right _ _
  have hcancel := exact_dickman_buchstab_general_cancellation hα_pos hβ_half hαβ_lt
  dsimp only at hcancel
  obtain ⟨δ, M, hδ_pos, hδ_top, hM1, _, hprops_T2, hprops_T3, hgrid_ineq⟩ :=
    exists_grid_approx_T1_T2_T3 hα_pos hβ_half hαβ_lt (show 0 < η / 16 by positivity)
  rw [hcancel] at hgrid_ineq
  set θ : ℝ := 1 - δ
  have hδ_64 : δ ≤ 1 / 64 := hδ_top.trans (min_le_right _ _)
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have h2α_gap : 2 * α + δ ≤ θ := by
    have hα3 : α < 1 / 3 := lt_of_lt_of_le hαβ_lt hβ₃_le
    dsimp [θ]; linarith
  -- 2. Tolerance budgets for BJS lower/upper bounds, box sums, and remainders
  set L_box : ℝ := (Real.log (1 / α) + 3) ^ 2
  have hLbox_pos : 0 < L_box := by
    have : 1 < 1 / α := (one_lt_div hα_pos).mpr (lt_of_lt_of_le hαβ_lt (by linarith))
    have := Real.log_pos this
    dsimp [L_box]; positivity
  set M_tot : ℕ := 1 + M + M * M
  have hMtot_pos : (0 : ℝ) < (M_tot : ℝ) := by exact_mod_cast (by dsimp [M_tot]; omega : 0 < M_tot)
  set δ_k : ℝ := η / (32 * (M_tot : ℝ) * (L_box + 1))
  have hδk_pos : 0 < δ_k := by dsimp [δ_k]; positivity
  -- 3. Obtain uniform thresholds for BJS lower/upper bounds
  obtain ⟨X_lb, hXlb4, h_bjs_lb⟩ := sublattice_bjs_lower hα_pos h2α_gap hθ1.le hδ_pos hδk_pos
  have hα_le_β : α ≤ β := hαβ_lt.le.trans (min_le_left _ _)
  have hα_lt1 : α < 1 := lt_of_lt_of_le hαβ_lt (by linarith)
  -- 4. Combine uniform `X` thresholds from `T₂` bins, `T₃` boxes, EH remainder, non-squarefree, and small-`m`
  choose X_u2_fn _ hXu2_bd using hex_T2_bin_bound hα_pos hβ_pos hα_le_β hα_lt1 hδ_pos hδk_pos hprops_T2
  choose X_u3_fn _ hXu3_bd using fun p : ℕ × ℕ =>
    hex_T3_box_bound hα_pos hβ_pos hβ₃_le hδ_pos hδk_pos hprops_T3 p.1 p.2
  set X_T2_all : ℕ := (Finset.range M).sup X_u2_fn
  set X_T3_all : ℕ := ((Finset.range M) ×ˢ (Finset.range M)).sup X_u3_fn
  obtain ⟨C_eh_rem, hCeh_pos, h_eh_rem⟩ := eh_tau_sq_sum_bound hEH hθ0 hθ1
  -- Log/power thresholds for remainders, `Bad_nsq`, and `Bad_small`
  set η_tail : ℝ := η / 16
  have hη_tail : 0 < η_tail := by dsimp [η_tail]; positivity
  -- (a) `(M_tot : ℝ) * C_eh_rem / (log X)^2 ≤ η_tail`
  set X_eh_tail : ℕ := max 4 (Nat.ceil (Real.exp (Real.sqrt ((M_tot : ℝ) * C_eh_rem / η_tail) + 1)))
  -- (b) `(M_tot : ℝ) * 32 * C_bd * (log X)^7 ≤ η_tail * X^δ`
  obtain ⟨X_bd_tail, _, hXbd_pow⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := η_tail / (32 * (M_tot : ℝ) * C_bd)) (α := δ) (by positivity) hδ_pos 7
  -- (c) `(log X)^2 ≤ (η_tail / 2) * X^α` and `4 ≤ X^α` (for `Bad_nsq`)
  obtain ⟨X_nsq1, _, hXnsq_pow⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := η_tail / 2) (α := α) (by positivity) hα_pos 2
  set X_nsq2 : ℕ := max 4 (Nat.ceil ((4 : ℝ) ^ (α⁻¹)))
  -- (d) `(log X)^2 ≤ η_tail * X^{δ_m}` (for `Bad_small`)
  obtain ⟨X_sm, _, hXsm_pow⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := η_tail) (α := δ_m) hη_tail hδm_pos 2
  set X₀ : ℕ := max X_lb (max X_T2_all (max X_T3_all
    (max X_eh_tail (max X_bd_tail (max X_nsq1 (max X_nsq2 X_sm))))))
  refine ⟨X₀, le_trans hXlb4 (le_max_left _ _), fun X M_even S hX hB_bd => ?_⟩
  have hX_lb : X_lb ≤ X := (le_max_left _ _).trans hX
  have hX_T2 : X_T2_all ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX_T3 : X_T3_all ≤ X := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hX_eh : X_eh_tail ≤ X :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hX
  have hX_bd : X_bd_tail ≤ X :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hX
  have hX_nsq1 : X_nsq1 ≤ X :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hX
  have hX_nsq2 : X_nsq2 ≤ X :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hX
  have hX_sm : X_sm ≤ X :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hX
  have hX4 : 4 ≤ X := hXlb4.trans hX_lb
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have he4 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h4X : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (he4.trans h4X))
  have hlogX : 0 < Real.log (X : ℝ) := lt_of_lt_of_le zero_lt_one hlogX1
  set Scale : ℝ := singularFactor M_even 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
  have hScale_ge : (1 / 2 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ Scale := by
    dsimp [Scale]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (singularFactor_ge_half M_even 1) hXpos.le) (by positivity)
  have hScale_ge_full : (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ 2 * Scale := by
    have h2 := mul_le_mul_of_nonneg_left hScale_ge (by norm_num : (0 : ℝ) ≤ 2)
    have hid : 2 * ((1 / 2 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) = (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
    rwa [hid] at h2
  have hScale_pos : 0 < Scale := lt_of_lt_of_le (by positivity) hScale_ge
  -- 5. Combinatorial 5-way pigeonhole decomposition of `I_sift`
  set I : Finset ℕ := S.cand.image S.shift
  set I_sift : Finset ℕ := I.filter (fun m => ∀ p ∈ siftPrimes M_even 1 ((X : ℝ) ^ α), ¬ p ∣ m)
  have hsieve_card : sieveCount I (fun _ => (1 : ℝ)) (siftPrimes M_even 1 ((X : ℝ) ^ α)) = (I_sift.card : ℝ) := by
    rw [sieveCount_const_one]
  set Good_I : Finset ℕ := I.filter (fun m =>
    m.Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ m = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε)
  set Bad_nsq : Finset ℕ := I_sift.filter (fun m => ¬ Squarefree m)
  set Bad_sm : Finset ℕ := I_sift.filter (fun m => (m : ℝ) < (X : ℝ) ^ (1 - δ_m))
  set Bad_T2_j : ℕ → Finset ℕ := fun j =>
    ((primeBin X (gridT2 β M j) (gridT2 β M (j + 1))).filter (fun p => ¬ p ∣ M_even)).biUnion
      (fun q₁ => (I.filter (fun m => q₁ ∣ m)).filter
        (fun m => ∀ p ∈ siftPrimes M_even 1 ((X : ℝ) ^ gridZ2 β δ M j), ¬ p ∣ m))
  set Bad_T2 : Finset ℕ := if β < 1 / 2 then (Finset.range M).biUnion Bad_T2_j else ∅
  set Bad_T3_ij : ℕ → ℕ → Finset ℕ := fun i j =>
    ((primeBin X (gridA3 α β₃ M i) (gridB3 α β₃ M i)).filter (fun p => ¬ p ∣ M_even)).biUnion
      (fun q₁ => ((primeBin X (gridC3 α β₃ M i j) (gridD3 α β₃ M i j)).filter (fun p => ¬ p ∣ M_even ∧ q₁ < p)).biUnion
        (fun q₂ => (I.filter (fun m => (q₁ * q₂) ∣ m)).filter
          (fun m => ∀ p ∈ siftPrimes (M_even * q₁) 1 ((X : ℝ) ^ gridZ3 α β₃ δ M i j), ¬ p ∣ m)))
  set Bad_T3 : Finset ℕ := (Finset.range M).biUnion (fun i => (Finset.range M).biUnion (fun j => Bad_T3_ij i j))
  have hrough_sift : ∀ m ∈ I_sift, ∀ p : ℕ, p.Prime → p ∣ m → (X : ℝ) ^ α ≤ (p : ℝ) := by
    intro m hm p hpP hpm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hsift⟩
    rcases Finset.mem_image.mp hmI with ⟨r, hrC, rfl⟩
    obtain ⟨_, _, hcop_mM⟩ := S.hshift_bounds r hrC
    have hpndvd : ¬ p ∣ M_even * 1 := fun hd => by
      rw [mul_one] at hd
      exact hpP.not_dvd_one (hcop_mM.gcd_eq_one ▸ Nat.dvd_gcd hpm hd)
    have hp2 : 2 < p := by
      rcases eq_or_lt_of_le hpP.two_le with rfl | hgt
      · exfalso; apply hpndvd; rw [mul_one]; exact even_iff_two_dvd.mp S.hEven
      · exact hgt
    by_contra hlt; push Not at hlt
    exact hsift p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt), hpP, hp2, hpndvd⟩) hpm
  -- 6. Cardinality inequality from `shifted_pigeonhole_card_le`
  have hcard_pigeon : (I_sift.card : ℝ) ≤
      (Good_I.card : ℝ) + (Bad_nsq.card : ℝ) + (Bad_sm.card : ℝ) + (Bad_T2.card : ℝ) + (Bad_T3.card : ℝ) :=
    shifted_pigeonhole_card_le S hX4 hM1 hexp_suff
  -- Relate `Good_I.card` to `Good_cand.card` via `S.hshift_inj`
  set Good_cand := S.cand.filter (fun p =>
    (S.shift p).Prime ∨ ∃ q₁ q₂ : ℕ,
      q₁.Prime ∧ q₂.Prime ∧ S.shift p = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε)
  have hgood_eq : Good_I.card = Good_cand.card := by
    have himg : Good_I = Good_cand.image S.shift := by
      ext m; simp only [Good_I, I, Good_cand, Finset.mem_filter, Finset.mem_image]
      exact ⟨by rintro ⟨⟨p, hp, rfl⟩, h⟩; exact ⟨p, ⟨hp, h⟩, rfl⟩,
        by rintro ⟨p, ⟨hp, h⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, h⟩⟩
    rw [himg]
    exact Finset.card_image_of_injOn (S.hshift_inj.mono fun p hp => (Finset.mem_filter.mp hp).1)
  -- 7. Assemble lower bound on `I_sift.card` and upper bounds on `Bad_*`
  set Rem_tot : ℝ := ∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 2) * (ehError X S.a_fn k + S.B_err)
  have hrem_single_le : ∑ m_s ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, (ehError X S.a_fn m_s + S.B_err) ≤ Rem_tot := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
      have : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
    have hsq : (1 : ℝ) ≤ (k.divisors.card : ℝ) ^ 2 := one_le_pow₀ hk1
    simpa using mul_le_mul_of_nonneg_right hsq (add_nonneg (ehError_nonneg _ _ _) S.hB_nn)
  have h_T1 : (4 * u_f (θ / α) / θ - δ_k) * Scale - Rem_tot ≤ (I_sift.card : ℝ) := by
    have h1 := h_bjs_lb X M_even S hX_lb
    rw [hsieve_card] at h1
    dsimp [Scale]; linarith
  have h_T2 : (Bad_T2.card : ℝ) ≤
      Scale * (4 * (if β < 1 / 2 then
          ∑ j ∈ Finset.range M,
            ∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)), (1 / u₁) * (u_F ((θ - u₁) / gridZ2 β δ M j) / (θ - u₁))
        else 0) + (M : ℝ) * (δ_k * (L_box + 1))) + (M : ℝ) * Rem_tot := by
    dsimp only [Bad_T2]
    split_ifs with hβ_lt
    · have hbu : (Finset.biUnion (Finset.range M) Bad_T2_j).card ≤ ∑ j ∈ Finset.range M, (Bad_T2_j j).card :=
        Finset.card_biUnion_le
      have hj_bd : ∀ j ∈ Finset.range M, ((Bad_T2_j j).card : ℝ) ≤
          Scale * (4 * (∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)),
            (1 / u₁) * (u_F ((θ - u₁) / gridZ2 β δ M j) / (θ - u₁))) + δ_k * (L_box + 1)) + Rem_tot := by
        intro j hj
        have hcard_j : ((Bad_T2_j j).card : ℝ) ≤
            ∑ q₁ ∈ (primeBin X (gridT2 β M j) (gridT2 β M (j + 1))).filter (fun p => ¬ p ∣ M_even),
              sieveCount (I.filter (fun m => q₁ ∣ m)) (fun _ => (1 : ℝ))
                (siftPrimes M_even 1 ((X : ℝ) ^ gridZ2 β δ M j)) := by
          simp_rw [sieveCount_const_one]
          exact_mod_cast (Finset.card_biUnion_le : (Bad_T2_j j).card ≤ _)
        have hle_X : X_u2_fn j ≤ X := (Finset.le_sup hj).trans hX_T2
        exact hcard_j.trans (hXu2_bd j hβ_lt (Finset.mem_range.mp hj) X M_even S hle_X)
      calc (((Finset.range M).biUnion Bad_T2_j).card : ℝ)
          ≤ ∑ j ∈ Finset.range M, ((Bad_T2_j j).card : ℝ) := by exact_mod_cast hbu
        _ ≤ ∑ j ∈ Finset.range M, (Scale * (4 * (∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)),
              (1 / u₁) * (u_F ((θ - u₁) / gridZ2 β δ M j) / (θ - u₁))) + δ_k * (L_box + 1)) + Rem_tot) :=
            Finset.sum_le_sum hj_bd
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
              ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, nsmul_eq_mul]
    · rw [Finset.card_empty, Nat.cast_zero]
      have hRem_nn : 0 ≤ Rem_tot := Finset.sum_nonneg fun k _ =>
        mul_nonneg (sq_nonneg (k.divisors.card : ℝ)) (add_nonneg (ehError_nonneg _ _ _) S.hB_nn)
      exact add_nonneg
        (mul_nonneg hScale_pos.le (add_nonneg (by norm_num)
          (mul_nonneg (Nat.cast_nonneg M) (mul_nonneg hδk_pos.le (by linarith [hLbox_pos])))))
        (mul_nonneg (Nat.cast_nonneg M) hRem_nn)
  have h_T3 : (Bad_T3.card : ℝ) ≤
      Scale * (4 * (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          ∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
            ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
              (1 / u₂) * (u_F ((θ - u₁ - u₂) / gridZ3 α β₃ δ M i j) / (θ - u₁ - u₂))) +
        ((M * M : ℕ) : ℝ) * (δ_k * (L_box + 1))) + ((M * M : ℕ) : ℝ) * Rem_tot := by
    have hij_bd : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, ((Bad_T3_ij i j).card : ℝ) ≤
        Scale * (4 * (∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
          ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
            (1 / u₂) * (u_F ((θ - u₁ - u₂) / gridZ3 α β₃ δ M i j) / (θ - u₁ - u₂))) +
          δ_k * (L_box + 1)) + Rem_tot := by
      intro i hi j hj
      have hcard_ij : ((Bad_T3_ij i j).card : ℝ) ≤
          ∑ q₁ ∈ (primeBin X (gridA3 α β₃ M i) (gridB3 α β₃ M i)).filter (fun p => ¬ p ∣ M_even),
            ∑ q₂ ∈ (primeBin X (gridC3 α β₃ M i j) (gridD3 α β₃ M i j)).filter (fun p => ¬ p ∣ M_even ∧ q₁ < p),
              sieveCount (I.filter (fun m => (q₁ * q₂) ∣ m)) (fun _ => (1 : ℝ))
                (siftPrimes (M_even * q₁) 1 ((X : ℝ) ^ gridZ3 α β₃ δ M i j)) := by
        simp_rw [sieveCount_const_one]
        have hnat : (Bad_T3_ij i j).card ≤
            ∑ q₁ ∈ (primeBin X (gridA3 α β₃ M i) (gridB3 α β₃ M i)).filter (fun p => ¬ p ∣ M_even),
              ∑ q₂ ∈ (primeBin X (gridC3 α β₃ M i j) (gridD3 α β₃ M i j)).filter (fun p => ¬ p ∣ M_even ∧ q₁ < p),
                ((I.filter (fun m => (q₁ * q₂) ∣ m)).filter
                  (fun m => ∀ p ∈ siftPrimes (M_even * q₁) 1 ((X : ℝ) ^ gridZ3 α β₃ δ M i j), ¬ p ∣ m)).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
        exact_mod_cast hnat
      have hmem_prod : (i, j) ∈ (Finset.range M) ×ˢ (Finset.range M) := Finset.mem_product.mpr ⟨hi, hj⟩
      have hle_X : X_u3_fn (i, j) ≤ X := (Finset.le_sup hmem_prod).trans hX_T3
      exact hcard_ij.trans (hXu3_bd (i, j) (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) X M_even S hle_X)
    have hbu_nat : Bad_T3.card ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (Bad_T3_ij i j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    calc (Bad_T3.card : ℝ)
        ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ((Bad_T3_ij i j).card : ℝ) := by exact_mod_cast hbu_nat
      _ ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
            (Scale * (4 * (∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
              ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
                (1 / u₂) * (u_F ((θ - u₁ - u₂) / gridZ3 α β₃ δ M i j) / (θ - u₁ - u₂))) +
              δ_k * (L_box + 1)) + Rem_tot) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hij_bd i hi j hj
      _ = _ := by
          have hinner_sum : ∀ i : ℕ,
              ∑ j ∈ Finset.range M,
                (Scale * (4 * (∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
                  ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
                    (1 / u₂) * (u_F ((θ - u₁ - u₂) / gridZ3 α β₃ δ M i j) / (θ - u₁ - u₂))) +
                  δ_k * (L_box + 1)) + Rem_tot) =
              Scale * (4 * ∑ j ∈ Finset.range M,
                (∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
                  ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
                    (1 / u₂) * (u_F ((θ - u₁ - u₂) / gridZ3 α β₃ δ M i j) / (θ - u₁ - u₂))) +
                (M : ℝ) * (δ_k * (L_box + 1))) + (M : ℝ) * Rem_tot := fun i => by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
              ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, nsmul_eq_mul]
          rw [Finset.sum_congr rfl fun i _ => hinner_sum i,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
          ring
  -- 8. Bound `Bad_nsq`, `Bad_sm`, `(M_tot : ℝ) * Rem_tot`, and `δ_k` error against `Scale`
  have h_nsq : (Bad_nsq.card : ℝ) ≤ 2 * η_tail * Scale := by
    have hXα4 : 4 ≤ (X : ℝ) ^ α := by
      have hge : (4 : ℝ) ^ (α⁻¹) ≤ (X : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 _).trans hX_nsq2)
      calc (4 : ℝ) = ((4 : ℝ) ^ (α⁻¹)) ^ α := by
            rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
        _ ≤ (X : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hge hα_pos.le
    have h1 : (Bad_nsq.card : ℝ) ≤ (X : ℝ) / ((X : ℝ) ^ α - 1) :=
      card_nonSquarefree_rough_le hX4 hα_pos (by linarith) I_sift
        (fun m hm => by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hm).1 with ⟨p, hp, rfl⟩
          exact ⟨by linarith [(S.hshift_bounds p hp).1], (S.hshift_bounds p hp).2.1⟩)
        hrough_sift
    have h2 : (X : ℝ) / ((X : ℝ) ^ α - 1) ≤ 2 * (X : ℝ) / (X : ℝ) ^ α := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      calc (X : ℝ) * (X : ℝ) ^ α
          ≤ (X : ℝ) * (2 * ((X : ℝ) ^ α - 1)) := mul_le_mul_of_nonneg_left (by linarith) hXpos.le
        _ = 2 * (X : ℝ) * ((X : ℝ) ^ α - 1) := by ring
    have hpow := hXnsq_pow X hX_nsq1
    have h3 : 2 * (X : ℝ) / (X : ℝ) ^ α ≤ η_tail * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      rw [show η_tail * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) = (η_tail * (X : ℝ)) / (Real.log (X : ℝ)) ^ 2 by ring,
        div_le_div_iff₀ (by linarith) (by positivity)]
      calc 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
          = (2 * (Real.log (X : ℝ)) ^ 2) * (X : ℝ) := by ring
        _ ≤ (η_tail * (X : ℝ) ^ α) * (X : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hXpos.le
        _ = η_tail * (X : ℝ) * (X : ℝ) ^ α := by ring
    calc (Bad_nsq.card : ℝ) ≤ η_tail * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := (h1.trans h2).trans h3
      _ ≤ η_tail * (2 * Scale) := mul_le_mul_of_nonneg_left hScale_ge_full hη_tail.le
      _ = 2 * η_tail * Scale := by ring
  have h_sm : (Bad_sm.card : ℝ) ≤ 2 * η_tail * Scale := by
    have hsub : Bad_sm ⊆ Finset.Icc 1 ⌊(X : ℝ) ^ (1 - δ_m)⌋₊ := fun m hm => by
      rcases Finset.mem_filter.mp hm with ⟨hmS, hlt⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hmS).1 with ⟨p, hp, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by linarith [(S.hshift_bounds p hp).1], Nat.le_floor hlt.le⟩
    have h1 : (Bad_sm.card : ℝ) ≤ (X : ℝ) ^ (1 - δ_m) := by
      have hnat : Bad_sm.card ≤ ⌊(X : ℝ) ^ (1 - δ_m)⌋₊ := by
        simpa using Finset.card_le_card hsub
      exact (by exact_mod_cast hnat : (Bad_sm.card : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have hpow := hXsm_pow X hX_sm
    have h2 : (X : ℝ) ^ (1 - δ_m) ≤ η_tail * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm _ ((Real.log (X : ℝ)) ^ 2)]
      calc (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (1 - δ_m)
          ≤ (η_tail * (X : ℝ) ^ δ_m) * (X : ℝ) ^ (1 - δ_m) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = η_tail * ((X : ℝ) ^ δ_m * (X : ℝ) ^ (1 - δ_m)) := by ring
        _ = η_tail * (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    calc (Bad_sm.card : ℝ) ≤ η_tail * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := h1.trans h2
      _ ≤ η_tail * (2 * Scale) := mul_le_mul_of_nonneg_left hScale_ge_full hη_tail.le
      _ = 2 * η_tail * Scale := by ring
  have h_rem_all : (M_tot : ℝ) * Rem_tot ≤ 4 * η_tail * Scale := by
    have hsplit : Rem_tot =
        (∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 2) * ehError X S.a_fn k) +
        (∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 2) * S.B_err) := by
      dsimp [Rem_tot]; simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 := h_eh_rem X hX4 S.a_fn S.ha_cop
    have h2 := sum_tau_sq_B_err_le hX4 hθ0 hθ1 S.hB_nn
    -- First part: `(M_tot : ℝ) * (C_eh_rem * X / (log X)^4) ≤ η_tail * (X / (log X)^2)`
    have hp1 : (M_tot : ℝ) * (C_eh_rem * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) ≤
        η_tail * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have hlog_ge : Real.sqrt ((M_tot : ℝ) * C_eh_rem / η_tail) ≤ Real.log (X : ℝ) := by
        have hceil_le : (Nat.ceil (Real.exp (Real.sqrt ((M_tot : ℝ) * C_eh_rem / η_tail) + 1)) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast (le_max_right 4 _).trans hX_eh
        have hl := (Real.log_exp _).symm.trans_le
          (Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans hceil_le))
        linarith
      have hsq_ge : (M_tot : ℝ) * C_eh_rem / η_tail ≤ (Real.log (X : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlog_ge 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have hmul_sq := (div_le_iff₀ hη_tail).mp hsq_ge
      rw [show (M_tot : ℝ) * (C_eh_rem * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) =
          ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (((M_tot : ℝ) * C_eh_rem) / (Real.log (X : ℝ)) ^ 2) by
            rw [div_mul_div_comm, show (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ 4 by ring]
            ring,
        mul_comm η_tail]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by positivity)
    -- Second part: `(M_tot : ℝ) * (B_err * X^θ * (2 log X)^4) ≤ η_tail * (X / (log X)^2)`
    have hp2 : (M_tot : ℝ) * (S.B_err * (X : ℝ) ^ θ * (2 * Real.log (X : ℝ)) ^ 4) ≤
        η_tail * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have hB_log : S.B_err ≤ 2 * C_bd * Real.log (X : ℝ) :=
        hB_bd.trans (calc C_bd * (1 + Real.log (X : ℝ))
            ≤ C_bd * (2 * Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hCbd.le
          _ = 2 * C_bd * Real.log (X : ℝ) := by ring)
      have hpow7 := hXbd_pow X hX_bd
      have hstep1 : (M_tot : ℝ) * (S.B_err * (X : ℝ) ^ θ * (2 * Real.log (X : ℝ)) ^ 4) ≤
          32 * (M_tot : ℝ) * C_bd * (Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (1 - δ) := by
        have : S.B_err * (X : ℝ) ^ θ * (2 * Real.log (X : ℝ)) ^ 4 ≤
            (2 * C_bd * Real.log (X : ℝ)) * (X : ℝ) ^ (1 - δ) * (2 * Real.log (X : ℝ)) ^ 4 := by
          dsimp [θ]; gcongr
        calc (M_tot : ℝ) * (S.B_err * (X : ℝ) ^ θ * (2 * Real.log (X : ℝ)) ^ 4)
            ≤ (M_tot : ℝ) * ((2 * C_bd * Real.log (X : ℝ)) * (X : ℝ) ^ (1 - δ) * (2 * Real.log (X : ℝ)) ^ 4) :=
              mul_le_mul_of_nonneg_left this hMtot_pos.le
          _ = 32 * (M_tot : ℝ) * C_bd * (Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (1 - δ) := by ring
      have hstep2 : 32 * (M_tot : ℝ) * C_bd * (Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (1 - δ) ≤
          η_tail * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm _ ((Real.log (X : ℝ)) ^ 2)]
        have hmul7 : 32 * (M_tot : ℝ) * C_bd * (Real.log (X : ℝ)) ^ 7 ≤ η_tail * (X : ℝ) ^ δ := by
          have hm := mul_le_mul_of_nonneg_left hpow7 (by positivity : 0 ≤ 32 * (M_tot : ℝ) * C_bd)
          have hid : 32 * (M_tot : ℝ) * C_bd * (η_tail / (32 * (M_tot : ℝ) * C_bd) * (X : ℝ) ^ δ) =
              η_tail * (X : ℝ) ^ δ := by
            rw [← mul_assoc (32 * (M_tot : ℝ) * C_bd),
              mul_div_cancel₀ _ (mul_pos (mul_pos (by norm_num) hMtot_pos) hCbd).ne']
          rwa [hid] at hm
        calc (Real.log (X : ℝ)) ^ 2 * (32 * (M_tot : ℝ) * C_bd * (Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (1 - δ))
            = (32 * (M_tot : ℝ) * C_bd * (Real.log (X : ℝ)) ^ 7) * (X : ℝ) ^ (1 - δ) := by ring
          _ ≤ (η_tail * (X : ℝ) ^ δ) * (X : ℝ) ^ (1 - δ) :=
              mul_le_mul_of_nonneg_right hmul7 (by positivity)
          _ = η_tail * ((X : ℝ) ^ δ * (X : ℝ) ^ (1 - δ)) := by ring
          _ = η_tail * (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
      exact hstep1.trans hstep2
    rw [hsplit, mul_add]
    have hm1 := mul_le_mul_of_nonneg_left h1 hMtot_pos.le
    have hm2 := mul_le_mul_of_nonneg_left h2 hMtot_pos.le
    calc (M_tot : ℝ) * (∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 2) * ehError X S.a_fn k) +
          (M_tot : ℝ) * (∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 2) * S.B_err)
        ≤ 2 * (η_tail * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) := by linarith
      _ ≤ 2 * (η_tail * (2 * Scale)) := by
          have := mul_le_mul_of_nonneg_left hScale_ge_full hη_tail.le
          linarith
      _ = 4 * η_tail * Scale := by ring
  have h_δk_err : (δ_k + ((M : ℝ) + ((M * M : ℕ) : ℝ)) * (δ_k * (L_box + 1))) * Scale ≤ 2 * η_tail * Scale := by
    refine mul_le_mul_of_nonneg_right ?_ hScale_pos.le
    have h1 : δ_k ≤ 1 * (δ_k * (L_box + 1)) := by
      calc δ_k = δ_k * 1 := (mul_one _).symm
        _ ≤ δ_k * (L_box + 1) := mul_le_mul_of_nonneg_left (by linarith) hδk_pos.le
        _ = 1 * (δ_k * (L_box + 1)) := (one_mul _).symm
    have hMcast : (1 : ℝ) + (M : ℝ) + ((M * M : ℕ) : ℝ) = (M_tot : ℝ) := by
      dsimp [M_tot]; push_cast; ring
    calc δ_k + ((M : ℝ) + ((M * M : ℕ) : ℝ)) * (δ_k * (L_box + 1))
        ≤ (1 + (M : ℝ) + ((M * M : ℕ) : ℝ)) * (δ_k * (L_box + 1)) := by linarith
      _ = (M_tot : ℝ) * (δ_k * (L_box + 1)) := by rw [hMcast]
      _ = η / 32 := by
          rw [show (M_tot : ℝ) * (δ_k * (L_box + 1)) = δ_k * ((M_tot : ℝ) * (L_box + 1)) by ring]
          dsimp [δ_k]
          rw [mul_assoc 32 (M_tot : ℝ) (L_box + 1), ← div_div,
            div_mul_cancel₀ _ (mul_pos hMtot_pos (by linarith [hLbox_pos])).ne']
      _ ≤ 2 * η_tail := by dsimp [η_tail]; linarith
  -- 9. Final linear combination closing the sharp Dickman lower bound!
  have hρ_lo1 : dickmanRho (1 / ε) - η / 4 ≤ dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) :=
    (le_max_left _ _).trans hρ_diff
  set I_1 : ℝ := u_f (θ / α) / θ
  set I_2 : ℝ := if β < 1 / 2 then
      ∑ j ∈ Finset.range M,
        ∫ u₁ in (gridT2 β M j)..(gridT2 β M (j + 1)), (1 / u₁) * (u_F ((θ - u₁) / gridZ2 β δ M j) / (θ - u₁))
    else 0
  set I_3 : ℝ := ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      ∫ u₁ in (gridA3 α β₃ M i)..(gridB3 α β₃ M i), (1 / u₁) *
        ∫ u₂ in (gridC3 α β₃ M i j)..(gridD3 α β₃ M i j),
          (1 / u₂) * (u_F ((θ - u₁ - u₂) / gridZ3 α β₃ δ M i j) / (θ - u₁ - u₂))
  have hgrid4 : 4 * (dickmanRho (1 / ε) - η / 4 - η / 16) * Scale ≤ 4 * (I_1 - I_2 - I_3) * Scale := by
    refine mul_le_mul_of_nonneg_right ?_ hScale_pos.le
    have hg : dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) - η / 16 ≤ I_1 - I_2 - I_3 := by
      simpa only [I_1, I_2, I_3, θ, β₃, η_tail] using hgrid_ineq
    linarith [hg, hρ_lo1]
  have halg_id :
      ((4 * I_1 - δ_k) * Scale - Rem_tot) -
      (Scale * (4 * I_2 + (M : ℝ) * (δ_k * (L_box + 1))) + (M : ℝ) * Rem_tot) -
      (Scale * (4 * I_3 + ((M * M : ℕ) : ℝ) * (δ_k * (L_box + 1))) + ((M * M : ℕ) : ℝ) * Rem_tot) =
      4 * (I_1 - I_2 - I_3) * Scale -
      (δ_k + ((M : ℝ) + ((M * M : ℕ) : ℝ)) * (δ_k * (L_box + 1))) * Scale -
      (Rem_tot + (M : ℝ) * Rem_tot + ((M * M : ℕ) : ℝ) * Rem_tot) := by ring
  have hMcast : (1 : ℝ) + (M : ℝ) + ((M * M : ℕ) : ℝ) = (M_tot : ℝ) := by
    dsimp [M_tot]; push_cast; ring
  have hRem_split : Rem_tot + (M : ℝ) * Rem_tot + ((M * M : ℕ) : ℝ) * Rem_tot = (M_tot : ℝ) * Rem_tot := by
    rw [← hMcast]; ring
  have htarget_eq : (2 * dickmanRho (1 / ε) - η) * (2 * singularFactor M_even 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
      (4 * dickmanRho (1 / ε) - 2 * η) * Scale := by
    dsimp [Scale]; ring
  rw [← hgood_eq, htarget_eq]
  have hη_id : 4 * (dickmanRho (1 / ε) - η / 4 - η / 16) * Scale -
      (2 * η_tail * Scale + 2 * η_tail * Scale + 4 * η_tail * Scale + 2 * η_tail * Scale) =
      (4 * dickmanRho (1 / ε) - (15 / 8) * η) * Scale := by
    dsimp [η_tail]; ring
  have hη_margin : (4 * dickmanRho (1 / ε) - 2 * η) * Scale ≤ (4 * dickmanRho (1 / ε) - (15 / 8) * η) * Scale :=
    mul_le_mul_of_nonneg_right (by linarith) hScale_pos.le
  change (4 * dickmanRho (1 / ε) - 2 * η) * Scale ≤ (Good_I.card : ℝ)
  have h_T1' : (4 * I_1 - δ_k) * Scale - Rem_tot ≤ (I_sift.card : ℝ) := by
    rw [show (4 * I_1 - δ_k) * Scale - Rem_tot = (4 * u_f (θ / α) / θ - δ_k) * Scale - Rem_tot by
      dsimp only [I_1]; ring]
    exact h_T1
  have h_T2' : (Bad_T2.card : ℝ) ≤ Scale * (4 * I_2 + (M : ℝ) * (δ_k * (L_box + 1))) + (M : ℝ) * Rem_tot := h_T2
  have h_T3' : (Bad_T3.card : ℝ) ≤ Scale * (4 * I_3 + ((M * M : ℕ) : ℝ) * (δ_k * (L_box + 1))) + ((M * M : ℕ) : ℝ) * Rem_tot := h_T3
  linarith [hcard_pigeon, h_T1', h_T2', h_T3', h_nsq, h_sm, h_rem_all, h_δk_err, hgrid4, halg_id, hRem_split, hη_id, hη_margin]

/-! ### Section 6: Public World-Record Theorems for Goldbach `(1 + (1 + ε))` and Shifted Twin Primes `(1 - (1 + ε))` -/

private def goldbachSetup (N : ℕ) (hN4 : 4 ≤ N) (hEven : Even N) : ShiftedPrimeSetup N N where
  cand := (Finset.Icc 2 (N - 2)).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  shift := fun p => N - p
  a_fn := fun k => if Nat.Coprime N k then N else 1
  B_err := 3 + (Nat.log 2 N : ℝ)
  hEven := hEven
  hM2 := by omega
  hMX := le_rfl
  hshift_inj := fun p₁ hp₁ p₂ hp₂ heq => by
    have h1 : p₁ ≤ N := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2; omega
    have h2 : p₂ ≤ N := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1).2; omega
    dsimp only at heq; omega
  hshift_bounds := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hI, hpP, hpnd⟩
    rcases Finset.mem_Icc.mp hI with ⟨hp2, hpN2⟩
    refine ⟨by omega, by omega, ?_⟩
    have hcop_pN : Nat.Coprime p N := hpP.coprime_iff_not_dvd.mpr hpnd
    exact Nat.coprime_of_dvd fun q hqP hq1 hq2 => by
      have hqp : q ∣ p := by
        have hadd := Nat.dvd_sub hq2 hq1
        rwa [show N - (N - p) = p by omega] at hadd
      exact hqP.not_dvd_one (hcop_pN.gcd_eq_one ▸ Nat.dvd_gcd hqp hq2)
  ha_cop := fun k _ => by
    split_ifs with h
    · exact h
    · exact Nat.coprime_one_left k
  hB_nn := by positivity
  hmass_approx := fun k hk1 hcop_kN => by
    have ha_eq : (if Nat.Coprime N k then N else 1) = N := by simp [hcop_kN.symm]
    set cand := (Finset.Icc 2 (N - 2)).filter (fun p => p.Prime ∧ ¬ p ∣ N)
    have himg_card : ((cand.image (fun p => N - p)).filter (fun m => k ∣ m)).card =
        (cand.filter (fun p => k ∣ N - p)).card := by
      have himg : (cand.image (fun p => N - p)).filter (fun m => k ∣ m) =
          (cand.filter (fun p => k ∣ N - p)).image (fun p => N - p) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_image]
        exact ⟨by rintro ⟨⟨p, hp, rfl⟩, h⟩; exact ⟨p, ⟨hp, h⟩, rfl⟩,
          by rintro ⟨p, ⟨hp, h⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, h⟩⟩
      rw [himg]
      refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => by
        have h1 : p₁ ≤ N := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).2; omega
        have h2 : p₂ ≤ N := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).2; omega
        omega
    rw [himg_card, ha_eq]
    have hmod_iff : ∀ p : ℕ, p ≤ N → (k ∣ N - p ↔ p % k = N % k) := fun p hpN => by
      constructor
      · intro hd
        have h := (Nat.modEq_zero_iff_dvd.mpr hd).add_right p
        rw [Nat.sub_add_cancel hpN, zero_add] at h
        exact h.symm
      · intro hm
        have hm' : N ≡ p [MOD k] := hm.symm
        exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' p
          (by rw [Nat.sub_add_cancel hpN, zero_add]; exact hm'))
    set A := cand.filter (fun p => k ∣ N - p)
    set B := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % k = N % k)
    have hAB : A ⊆ B := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpC, hkp⟩
      rcases Finset.mem_filter.mp hpC with ⟨hI, hpP, _⟩
      rcases Finset.mem_Icc.mp hI with ⟨hp2, hpN2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpP, (hmod_iff p (by omega)).mp hkp⟩
    have hsdiff : B \ A ⊆ ({1, N - 1, N} : Finset ℕ) ∪ N.primeFactors := fun p hp => by
      rcases Finset.mem_sdiff.mp hp with ⟨hpB, hnpA⟩
      rcases Finset.mem_filter.mp hpB with ⟨hI, hpP, hpk⟩
      rcases Finset.mem_Icc.mp hI with ⟨hp1, hpN⟩
      by_cases hbd : p = 1 ∨ p = N - 1 ∨ p = N
      · exact Finset.mem_union_left _ (by rcases hbd with rfl | rfl | rfl <;> simp)
      · refine Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpP, ?_, by omega⟩)
        by_contra hpnd
        exact hnpA (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, by omega⟩, hpP, hpnd⟩,
            (hmod_iff p hpN).mpr hpk⟩)
    have hcard_diff : B.card - A.card ≤ 3 + Nat.log 2 N := by
      have hsd : (B \ A).card = B.card - A.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
      rw [← hsd]
      have h3 : ({1, N - 1, N} : Finset ℕ).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      exact (Finset.card_le_card hsdiff).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add h3 (SieveDirect.primeFactors_card_le_log2 (by omega))))
    have hAB_card := Finset.card_le_card hAB
    unfold primeModCount
    change |(A.card : ℝ) - (B.card : ℝ)| ≤ 3 + (Nat.log 2 N : ℝ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hAB_card)), ← Nat.cast_sub hAB_card]
    exact_mod_cast hcard_diff

/-- **World-Record Conditional Theorem A1 (Sharp Dickman Asymptotic)**:
Assuming `StandardElliottHalberstam`, for every `ε > 0` and `η > 0`, every sufficiently large even `N`
has at least `(2 * dickmanRho (1 / ε) - η) * (2 * singularFactor N 1) * N / (log N)^2` primes `p`
with `N - p` prime or `N - p = q₁ * q₂` (`q₁, q₂` prime, `q₁ ≤ q₂ ^ ε`). -/
theorem eh_implies_goldbach_one_plus_one_plus_eps_asymptotic
    (hEH : StandardElliottHalberstam) :
    ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        (2 * dickmanRho (1 / ε) - η) * (2 * singularFactor N 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        ((((Finset.Icc 2 (N - 2)).filter (fun p =>
            p.Prime ∧ ((N - p).Prime ∨ ∃ q₁ q₂ : ℕ,
              q₁.Prime ∧ q₂.Prime ∧ N - p = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε))).card : ℕ) : ℝ) := by
  intro ε η hε hη
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_bd : ℝ := 3 + 1 / Real.log 2
  obtain ⟨N₀, hN₀4, h_uni⟩ := eh_unified_one_plus_eps_asymptotic hEH hε hη (show 0 < C_bd by dsimp [C_bd]; positivity)
  refine ⟨N₀, hN₀4, fun N hN hEven => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  let S := goldbachSetup N hN4 hEven
  have hB_bd : S.B_err ≤ C_bd * (1 + Real.log (N : ℝ)) := by
    change 3 + (Nat.log 2 N : ℝ) ≤ (3 + 1 / Real.log 2) * (1 + Real.log (N : ℝ))
    have h1 := SieveDirect.nat_log2_le_real_log_div (by omega : 2 ≤ N)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hdiv_nn : 0 ≤ 1 / Real.log 2 := by positivity
    have h1' : (Nat.log 2 N : ℝ) ≤ (1 / Real.log 2) * Real.log (N : ℝ) := by
      simpa [div_eq_mul_inv, one_div, mul_comm] using h1
    nlinarith
  have hres := h_uni N N S hN hB_bd
  have hsub : S.cand.filter (fun p =>
      (S.shift p).Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ S.shift p = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε) ⊆
      (Finset.Icc 2 (N - 2)).filter (fun p =>
        p.Prime ∧ ((N - p).Prime ∨ ∃ q₁ q₂ : ℕ,
          q₁.Prime ∧ q₂.Prime ∧ N - p = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpC, hgood⟩
    rcases Finset.mem_filter.mp hpC with ⟨hI, hpP, _⟩
    exact Finset.mem_filter.mpr ⟨hI, hpP, hgood⟩
  exact hres.trans (by exact_mod_cast Finset.card_le_card hsub)

/-- **World-Record Conditional Corollary A1' (Goldbach Proposition `(1 + (1 + ε))`)**:
Assuming `StandardElliottHalberstam`, for every `ε > 0`, every sufficiently large even `N`
satisfies `N = p + q` (`p, q` prime) or `N = p + q₁ * q₂` (`p, q₁, q₂` prime, `q₁ ≤ q₂ ^ ε`). -/
theorem eh_implies_goldbach_one_plus_one_plus_eps
    (hEH : StandardElliottHalberstam) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        ∃ p : ℕ, p.Prime ∧
          ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
           (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε ∧ N = p + q₁ * q₂)) := by
  intro ε hε
  have hρ_pos : 0 < dickmanRho (1 / ε) := dickmanRho_pos (by linarith [one_div_pos.mpr hε])
  obtain ⟨N₀, hN₀4, hasymp⟩ := eh_implies_goldbach_one_plus_one_plus_eps_asymptotic hEH ε
    (dickmanRho (1 / ε)) hε hρ_pos
  refine ⟨N₀, hN₀4, fun N hN hEven => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hlb := hasymp N hN hEven
  have hsf_pos := singularFactor_pos N 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlhs_pos : 0 < (2 * dickmanRho (1 / ε) - dickmanRho (1 / ε)) * (2 * singularFactor N 1) *
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [show 2 * dickmanRho (1 / ε) - dickmanRho (1 / ε) = dickmanRho (1 / ε) by ring]
    positivity
  have hcard_pos : 0 < ((Finset.Icc 2 (N - 2)).filter (fun p =>
      p.Prime ∧ ((N - p).Prime ∨ ∃ q₁ q₂ : ℕ,
        q₁.Prime ∧ q₂.Prime ∧ N - p = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε))).card := by
    have hR : (0 : ℝ) < _ := lt_of_lt_of_le hlhs_pos hlb
    exact_mod_cast hR
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  rcases Finset.mem_filter.mp hp with ⟨hI, hpP, hgood⟩
  have hpN : p ≤ N := by have := (Finset.mem_Icc.mp hI).2; omega
  refine ⟨p, hpP, ?_⟩
  rcases hgood with hP1 | ⟨q₁, q₂, hq₁P, hq₂P, heq, hle⟩
  · exact Or.inl ⟨N - p, hP1, (Nat.add_sub_of_le hpN).symm⟩
  · exact Or.inr ⟨q₁, q₂, hq₁P, hq₂P, hle, by omega⟩

private def twinSetup (X h : ℕ) (hh : 1 ≤ h) (hXh : 4 * h + 4 ≤ X) : ShiftedPrimeSetup X (2 * h) where
  cand := (Finset.Icc 2 (X - 2 * h)).filter (fun p => p.Prime ∧ ¬ p ∣ 2 * h)
  shift := fun p => p + 2 * h
  a_fn := fun k => if Nat.Coprime (2 * h) k then k - (2 * h) % k else 1
  B_err := ((2 * h + 3 + (2 * h).primeFactors.card : ℕ) : ℝ)
  hEven := ⟨h, by ring⟩
  hM2 := by omega
  hMX := by exact_mod_cast (by omega : 2 * h ≤ X)
  hshift_inj := fun p₁ _ p₂ _ heq => by dsimp only at heq; omega
  hshift_bounds := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hI, hpP, hpnd⟩
    rcases Finset.mem_Icc.mp hI with ⟨hp2, hpX⟩
    refine ⟨by omega, by omega, ?_⟩
    have hcop : Nat.Coprime p (2 * h) := hpP.coprime_iff_not_dvd.mpr hpnd
    exact Nat.coprime_of_dvd fun q hqP hq1 hq2 => by
      have hqp : q ∣ p := by
        have hsub := Nat.dvd_sub hq1 hq2
        rwa [Nat.add_sub_cancel] at hsub
      exact hqP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqp hq2)
  ha_cop := fun k hk1 => by
    split_ifs with hcop
    · rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simp
      · set r := (2 * h) % k
        have hr_lt : r < k := Nat.mod_lt _ (by omega)
        have hr_cop : Nat.Coprime r k := by
          dsimp [r, Nat.Coprime]
          rw [← Nat.gcd_rec k (2 * h), Nat.gcd_comm]
          exact hcop
        refine Nat.coprime_of_dvd fun q hqP hq1 hq2 => ?_
        have hqr : q ∣ r := by
          have hsub := Nat.dvd_sub hq2 hq1
          rwa [show k - (k - r) = r by omega] at hsub
        exact hqP.not_dvd_one (hr_cop.gcd_eq_one ▸ Nat.dvd_gcd hqr hq2)
    · exact Nat.coprime_one_left k
  hB_nn := Nat.cast_nonneg _
  hmass_approx := fun k hk1 hcop_k => by
    have ha_eq : (if Nat.Coprime (2 * h) k then k - (2 * h) % k else 1) = k - (2 * h) % k := by
      simp [hcop_k.symm]
    set cand := (Finset.Icc 2 (X - 2 * h)).filter (fun p => p.Prime ∧ ¬ p ∣ 2 * h)
    have himg_card : ((cand.image (fun p => p + 2 * h)).filter (fun m => k ∣ m)).card =
        (cand.filter (fun p => k ∣ p + 2 * h)).card := by
      have himg : (cand.image (fun p => p + 2 * h)).filter (fun m => k ∣ m) =
          (cand.filter (fun p => k ∣ p + 2 * h)).image (fun p => p + 2 * h) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_image]
        exact ⟨by rintro ⟨⟨p, hp, rfl⟩, hd⟩; exact ⟨p, ⟨hp, hd⟩, rfl⟩,
          by rintro ⟨p, ⟨hp, hd⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hd⟩⟩
      rw [himg]
      exact Finset.card_image_of_injOn fun p₁ _ p₂ _ heq => by omega
    rw [himg_card, ha_eq]
    have hmod_iff : ∀ p : ℕ, k ∣ p + 2 * h ↔ p % k = (k - (2 * h) % k) % k := fun p => by
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · exact ⟨fun _ => by omega, fun _ => one_dvd _⟩
      · set r := (2 * h) % k
        have hr_lt : r < k := Nat.mod_lt _ (by omega)
        have hr_pos : 0 < r := by
          by_contra hr0
          have hk_dvd : k ∣ 2 * h := Nat.dvd_of_mod_eq_zero (by omega)
          have h1 : k ∣ 1 := hcop_k.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl k) hk_dvd
          have hk_le1 := Nat.le_of_dvd zero_lt_one h1
          omega
        have hkr_mod : (k - r) % k = k - r := Nat.mod_eq_of_lt (by omega)
        rw [hkr_mod]
        constructor
        · intro hd
          have hm : (p + 2 * h) % k = 0 := Nat.mod_eq_zero_of_dvd hd
          rw [Nat.add_mod] at hm
          have hpm_lt : p % k < k := Nat.mod_lt _ (by omega)
          have hsum_lt : p % k + r < 2 * k := by omega
          have hsum_pos : 0 < p % k + r := by omega
          have hd_sum : k ∣ p % k + r := Nat.dvd_of_mod_eq_zero hm
          rcases hd_sum with ⟨q, hq⟩
          have hq_pos : 0 < q := by
            by_contra hq0
            have hq_eq : q = 0 := by omega
            rw [hq_eq, mul_zero] at hq
            omega
          have hq_lt2 : q < 2 := by
            by_contra hq2
            have hmul2 : k * 2 ≤ k * q := Nat.mul_le_mul_left k (by omega)
            omega
          have hq1 : q = 1 := by omega
          rw [hq1, mul_one] at hq
          omega
        · intro hpeq
          apply Nat.dvd_of_mod_eq_zero
          rw [Nat.add_mod]
          change (p % k + r) % k = 0
          rw [hpeq, show k - r + r = k by omega, Nat.mod_self]
    set A := cand.filter (fun p => k ∣ p + 2 * h)
    set B := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % k = (k - (2 * h) % k) % k)
    have hAB : A ⊆ B := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpC, hkp⟩
      rcases Finset.mem_filter.mp hpC with ⟨hI, hpP, _⟩
      rcases Finset.mem_Icc.mp hI with ⟨hp2, hpX⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpP, (hmod_iff p).mp hkp⟩
    have hsdiff : B \ A ⊆ ({1} : Finset ℕ) ∪ Finset.Icc (X - 2 * h + 1) X ∪ (2 * h).primeFactors := fun p hp => by
      rcases Finset.mem_sdiff.mp hp with ⟨hpB, hnpA⟩
      rcases Finset.mem_filter.mp hpB with ⟨hI, hpP, hpk⟩
      rcases Finset.mem_Icc.mp hI with ⟨hp1, hpX⟩
      by_cases hp_hi : X - 2 * h < p
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hpX⟩))
      · refine Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpP, ?_, by omega⟩)
        by_contra hpnd
        exact hnpA (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, by omega⟩, hpP, hpnd⟩,
            (hmod_iff p).mpr hpk⟩)
    have hcard_diff : B.card - A.card ≤ 2 * h + 3 + (2 * h).primeFactors.card := by
      have hsd : (B \ A).card = B.card - A.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
      rw [← hsd]
      have h_tail : (Finset.Icc (X - 2 * h + 1) X).card ≤ 2 * h := by rw [Nat.card_Icc]; omega
      calc (B \ A).card
          ≤ (({1} : Finset ℕ) ∪ Finset.Icc (X - 2 * h + 1) X ∪ (2 * h).primeFactors).card :=
            Finset.card_le_card hsdiff
        _ ≤ (({1} : Finset ℕ) ∪ Finset.Icc (X - 2 * h + 1) X).card + (2 * h).primeFactors.card :=
            Finset.card_union_le _ _
        _ ≤ ({1} : Finset ℕ).card + (Finset.Icc (X - 2 * h + 1) X).card + (2 * h).primeFactors.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 2 * h + 3 + (2 * h).primeFactors.card := by simp only [Finset.card_singleton]; omega
    have hAB_card := Finset.card_le_card hAB
    unfold primeModCount
    change |(A.card : ℝ) - (B.card : ℝ)| ≤ ((2 * h + 3 + (2 * h).primeFactors.card : ℕ) : ℝ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hAB_card)), ← Nat.cast_sub hAB_card]
    exact_mod_cast hcard_diff

/-- **World-Record Conditional Theorem A2 (Shifted Twin Prime `(1 - (1 + ε))` Sharp Dickman Asymptotic)**:
Assuming `StandardElliottHalberstam`, for every `ε > 0`, `η > 0`, and positive shift `h ≥ 1`,
for all sufficiently large `X`, there are at least
`(2 * dickmanRho (1 / ε) - η) * (2 * singularFactor (2 * h) 1) * X / (log X)^2`
primes `p ≤ X` such that `p + 2 * h` is either prime or `q₁ * q₂` (`q₁, q₂` prime, `q₁ ≤ q₂ ^ ε`). -/
theorem eh_implies_shifted_twin_prime_one_minus_one_plus_eps_asymptotic
    (hEH : StandardElliottHalberstam) :
    ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ h : ℕ, 1 ≤ h →
      ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        (2 * dickmanRho (1 / ε) - η) * (2 * singularFactor (2 * h) 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
        ((((Finset.Icc 2 X).filter (fun p =>
            p.Prime ∧ ((p + 2 * h).Prime ∨ ∃ q₁ q₂ : ℕ,
              q₁.Prime ∧ q₂.Prime ∧ p + 2 * h = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε))).card : ℕ) : ℝ) := by
  intro ε η hε hη h hh
  set C_bd : ℝ := ((2 * h + 3 + (2 * h).primeFactors.card : ℕ) : ℝ) + 1
  obtain ⟨X₁, hX₁4, h_uni⟩ := eh_unified_one_plus_eps_asymptotic hEH hε hη (show 0 < C_bd by dsimp [C_bd]; positivity)
  refine ⟨max X₁ (4 * h + 4), le_trans hX₁4 (le_max_left _ _), fun X hX => ?_⟩
  have hX_1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hXh : 4 * h + 4 ≤ X := (le_max_right _ _).trans hX
  let S := twinSetup X h hh hXh
  have hB_bd : S.B_err ≤ C_bd * (1 + Real.log (X : ℝ)) := by
    change ((2 * h + 3 + (2 * h).primeFactors.card : ℕ) : ℝ) ≤ C_bd * (1 + Real.log (X : ℝ))
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hC_nn : 0 ≤ C_bd := by dsimp [C_bd]; positivity
    dsimp [C_bd]; nlinarith
  have hres := h_uni X (2 * h) S hX_1 hB_bd
  have hsub : S.cand.filter (fun p =>
      (S.shift p).Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ S.shift p = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε) ⊆
      (Finset.Icc 2 X).filter (fun p =>
        p.Prime ∧ ((p + 2 * h).Prime ∨ ∃ q₁ q₂ : ℕ,
          q₁.Prime ∧ q₂.Prime ∧ p + 2 * h = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpC, hgood⟩
    rcases Finset.mem_filter.mp hpC with ⟨hI, hpP, _⟩
    rcases Finset.mem_Icc.mp hI with ⟨hp2, hpX⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, by omega⟩, hpP, hgood⟩
  exact hres.trans (by exact_mod_cast Finset.card_le_card hsub)

/-- **World-Record Conditional Corollary A2' (Infinitely Many Shifted Twin Primes `(1 - (1 + ε))`)**:
Assuming `StandardElliottHalberstam`, for every `ε > 0` and every `h ≥ 1`, there are infinitely
many primes `p` such that `p + 2 * h` is either prime or `q₁ * q₂` with `q₁, q₂` prime and `q₁ ≤ q₂ ^ ε`. -/
theorem eh_implies_shifted_twin_prime_one_minus_one_plus_eps
    (hEH : StandardElliottHalberstam) :
    ∀ ε : ℝ, 0 < ε → ∀ h : ℕ, 1 ≤ h → ∀ M_low : ℕ,
      ∃ p : ℕ, M_low ≤ p ∧ p.Prime ∧
        ((p + 2 * h).Prime ∨
         (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε ∧ p + 2 * h = q₁ * q₂)) := by
  intro ε hε h hh M_low
  have hρ_pos : 0 < dickmanRho (1 / ε) := dickmanRho_pos (by linarith [one_div_pos.mpr hε])
  obtain ⟨X₀, hX₀4, hasymp⟩ := eh_implies_shifted_twin_prime_one_minus_one_plus_eps_asymptotic hEH ε
    (dickmanRho (1 / ε)) hε hρ_pos h hh
  -- Pick `X` large enough so the count strictly exceeds `M_low`
  obtain ⟨X_grow, _, hgrow⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := dickmanRho (1 / ε) / ((M_low : ℝ) + 1)) (α := 1 / 2)
    (by positivity) (by norm_num) 2
  set X : ℕ := max X₀ (max X_grow 16)
  have hX_0 : X₀ ≤ X := le_max_left _ _
  have hX_g : X_grow ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have hX16 : 16 ≤ X := (le_max_right _ _).trans (le_max_right _ _)
  have hlb := hasymp X hX_0
  have hsf_ge : (1 : ℝ) ≤ 2 * singularFactor (2 * h) 1 := by linarith [singularFactor_ge_half (2 * h) 1]
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpow := hgrow X hX_g
  have hlhs_gt : (M_low : ℝ) < (2 * dickmanRho (1 / ε) - dickmanRho (1 / ε)) *
      (2 * singularFactor (2 * h) 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [show 2 * dickmanRho (1 / ε) - dickmanRho (1 / ε) = dickmanRho (1 / ε) by ring]
    have hX_half : (1 : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < X)) (by norm_num)
    have hmul1 : ((M_low : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 ≤ dickmanRho (1 / ε) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (M_low : ℝ) + 1)
      have hid : ((M_low : ℝ) + 1) * (dickmanRho (1 / ε) / ((M_low : ℝ) + 1) * (X : ℝ) ^ (1 / 2 : ℝ)) =
          dickmanRho (1 / ε) * (X : ℝ) ^ (1 / 2 : ℝ) := by field_simp [(by positivity : (M_low : ℝ) + 1 ≠ 0)]
      rwa [hid] at hm
    have hX_gt_half : (X : ℝ) ^ (1 / 2 : ℝ) < (X : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < X)) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [lt_div_iff₀ (by positivity)]
    calc (M_low : ℝ) * (Real.log (X : ℝ)) ^ 2
        < ((M_low : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 := by nlinarith [sq_pos_of_pos hlog_pos]
      _ ≤ dickmanRho (1 / ε) * (X : ℝ) ^ (1 / 2 : ℝ) := hmul1
      _ ≤ dickmanRho (1 / ε) * (X : ℝ) := mul_le_mul_of_nonneg_left hX_gt_half.le hρ_pos.le
      _ = (dickmanRho (1 / ε) * (X : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (dickmanRho (1 / ε) * (X : ℝ)) * (2 * singularFactor (2 * h) 1) :=
          mul_le_mul_of_nonneg_left hsf_ge (mul_nonneg hρ_pos.le hXpos.le)
      _ = dickmanRho (1 / ε) * (2 * singularFactor (2 * h) 1) * (X : ℝ) := by ring
  set Good_set := (Finset.Icc 2 X).filter (fun p =>
    p.Prime ∧ ((p + 2 * h).Prime ∨ ∃ q₁ q₂ : ℕ,
      q₁.Prime ∧ q₂.Prime ∧ p + 2 * h = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ε))
  have hcard_gt : M_low < Good_set.card := by
    have hR : (M_low : ℝ) < (Good_set.card : ℝ) := lt_of_lt_of_le hlhs_gt hlb
    exact_mod_cast hR
  have hnot_sub : ¬ Good_set ⊆ Finset.range M_low := fun hsub => by
    have hle : Good_set.card ≤ M_low := by simpa using Finset.card_le_card hsub
    omega
  obtain ⟨p, hpG, hp_not_lt⟩ := Finset.not_subset.mp hnot_sub
  rw [Finset.mem_range, not_lt] at hp_not_lt
  rcases Finset.mem_filter.mp hpG with ⟨_, hpP, hgood⟩
  refine ⟨p, hp_not_lt, hpP, ?_⟩
  rcases hgood with hP1 | ⟨q₁, q₂, hq₁P, hq₂P, heq, hle⟩
  · exact Or.inl hP1
  · exact Or.inr ⟨q₁, q₂, hq₁P, hq₂P, hle, heq⟩

end ElliottHalberstamOnePlusEps
