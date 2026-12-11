import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.CoarseMeshCheck

namespace CoarseAnalyticAux

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

/-! ### 1. One-sided chord and trapezoid error bounds -/

/-- Linear chord joining `(a, g a)` and `(b, g b)`. -/
noncomputable def chord (g : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  g a + (g b - g a) / (b - a) * (x - a)

theorem chord_eq_convex (g : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    chord g a b x = ((b - x) / (b - a)) * g a + ((x - a) / (b - a)) * g b := by
  unfold chord
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [hba]
  ring

theorem chord_upper_of_secondDeriv_ge {g g' g'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hd1 : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x)
    (hd2 : ∀ x ∈ Set.Ioo a b, HasDerivAt g' (g'' x) x)
    (hM : ∀ x ∈ Set.Ioo a b, -M ≤ g'' x) :
    ∀ x ∈ Set.Icc a b, g x ≤ chord g a b x + (M / 2) * (x - a) * (b - x) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  set s : ℝ := (g b - g a) / (b - a)
  let ψ : ℝ → ℝ := fun x => g x - (g a + s * (x - a)) - (M / 2) * (x - a) * (b - x)
  let ψ' : ℝ → ℝ := fun x => g' x - s - (M / 2) * (a + b - 2 * x)
  have hψa : ψ a = 0 := by
    dsimp [ψ]
    ring
  have hψb : ψ b = 0 := by
    dsimp [ψ, s]
    field_simp [hba]
    ring
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) := by
    refine (hcont.sub ?_).sub ?_
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    · exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
        (continuousOn_const.sub continuousOn_id)
  have hψ_d1 : ∀ x ∈ Set.Ioo a b, HasDerivAt ψ (ψ' x) x := by
    intro x hx
    have h1 := hd1 x hx
    have h2 : HasDerivAt (fun t : ℝ => g a + s * (t - a)) s x := by
      have ht : HasDerivAt (fun t : ℝ => t - a) 1 x := by
        simpa using (hasDerivAt_id x).sub_const a
      convert (ht.const_mul s).const_add (g a) using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ => (M / 2) * (t - a) * (b - t)) ((M / 2) * (a + b - 2 * x)) x := by
      have ht1 : HasDerivAt (fun t : ℝ => t - a) 1 x := by
        simpa using (hasDerivAt_id x).sub_const a
      have ht2 : HasDerivAt (fun t : ℝ => b - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub b
      have hm := (ht1.const_mul (M / 2)).mul ht2
      convert hm using 1
      ring
    exact (h1.sub h2).sub h3
  have hψ_d2 : ∀ x ∈ Set.Ioo a b, HasDerivAt ψ' (g'' x + M) x := by
    intro x hx
    have h1 := hd2 x hx
    have h2 : HasDerivAt (fun t : ℝ => (M / 2) * (a + b - 2 * t)) (-M) x := by
      have ht : HasDerivAt (fun t : ℝ => a + b - 2 * t) (-2) x := by
        have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
          simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
        simpa using h2t.const_sub (a + b)
      convert ht.const_mul (M / 2) using 1
      ring
    convert (h1.sub_const s).sub h2 using 1
    ring
  intro x hx
  have hψ_le : ψ x ≤ 0 := by
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · linarith [hψa]
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · linarith [hψb]
    by_contra hpos
    push Not at hpos
    have hcont_ax : ContinuousOn ψ (Set.Icc a x) :=
      hψ_cont.mono fun t ht => ⟨ht.1, ht.2.trans hx.2⟩
    have hd1_ax : ∀ t ∈ Set.Ioo a x, HasDerivAt ψ (ψ' t) t := fun t ht =>
      hψ_d1 t ⟨ht.1, ht.2.trans hxb⟩
    obtain ⟨u, hu, hψu⟩ := exists_hasDerivAt_eq_slope ψ ψ' hax hcont_ax hd1_ax
    have hu_pos : 0 < ψ' u := by
      rw [hψu, hψa, sub_zero]
      exact div_pos hpos (sub_pos.mpr hax)
    have hcont_xb : ContinuousOn ψ (Set.Icc x b) :=
      hψ_cont.mono fun t ht => ⟨hx.1.trans ht.1, ht.2⟩
    have hd1_xb : ∀ t ∈ Set.Ioo x b, HasDerivAt ψ (ψ' t) t := fun t ht =>
      hψ_d1 t ⟨hax.trans ht.1, ht.2⟩
    obtain ⟨v, hv, hψv⟩ := exists_hasDerivAt_eq_slope ψ ψ' hxb hcont_xb hd1_xb
    have hv_neg : ψ' v < 0 := by
      rw [hψv, hψb, zero_sub]
      exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hxb)
    have huv : u < v := hu.2.trans hv.1
    have hcont_uv : ContinuousOn ψ' (Set.Icc u v) := by
      intro t ht
      have ht_oo : t ∈ Set.Ioo a b := ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩
      exact (hψ_d2 t ht_oo).continuousAt.continuousWithinAt
    have hd2_uv : ∀ t ∈ Set.Ioo u v, HasDerivAt ψ' (g'' t + M) t := fun t ht =>
      hψ_d2 t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
    obtain ⟨w, hw, hψw⟩ := exists_hasDerivAt_eq_slope ψ' (fun t => g'' t + M) huv hcont_uv hd2_uv
    have hw_oo : w ∈ Set.Ioo a b := ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩
    have hneg : g'' w + M < 0 := by
      rw [hψw]
      exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr huv)
    linarith [hM w hw_oo]
  dsimp [ψ, s] at hψ_le
  unfold chord
  linarith

theorem chord_lower_of_secondDeriv_le {g g' g'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hd1 : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x)
    (hd2 : ∀ x ∈ Set.Ioo a b, HasDerivAt g' (g'' x) x)
    (hM : ∀ x ∈ Set.Ioo a b, g'' x ≤ M) :
    ∀ x ∈ Set.Icc a b, chord g a b x - (M / 2) * (x - a) * (b - x) ≤ g x := by
  have hup := chord_upper_of_secondDeriv_ge (g := fun x => -g x) (g' := fun x => -g' x)
    (g'' := fun x => -g'' x) (M := M) hab hcont.neg
    (fun x hx => (hd1 x hx).neg) (fun x hx => (hd2 x hx).neg)
    (fun x hx => by linarith [hM x hx])
  intro x hx
  have h := hup x hx
  unfold chord at h ⊢
  have heq : -g a + (-g b - -g a) / (b - a) * (x - a) = -(g a + (g b - g a) / (b - a) * (x - a)) := by
    ring
  linarith

theorem mul_sub_le_sq_div_four {a b x : ℝ} :
    (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
  have h : (b - a) ^ 2 - 4 * (x - a) * (b - x) = (2 * x - a - b) ^ 2 := by ring
  nlinarith [sq_nonneg (2 * x - a - b)]

theorem integral_chord {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, chord g a b x = (b - a) / 2 * (g a + g b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  set s : ℝ := (g b - g a) / (b - a)
  let F : ℝ → ℝ := fun x => g a * (x - a) + s / 2 * (x - a) ^ 2
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt F (chord g a b x) x := by
    intro x _
    have ht : HasDerivAt (fun t : ℝ => t - a) 1 x := by
      simpa using (hasDerivAt_id x).sub_const a
    have h1 := ht.const_mul (g a)
    have h2 : HasDerivAt (fun t : ℝ => s / 2 * (t - a) ^ 2) (s * (x - a)) x := by
      have hp := ht.pow 2
      convert hp.const_mul (s / 2) using 1
      ring
    convert h1.add h2 using 1
    unfold chord
    dsimp [s]
    ring
  have hint : IntervalIntegrable (chord g a b) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    unfold chord
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp [F, s]
  field_simp [hba]
  ring

theorem integral_quad_bubble (a b : ℝ) :
    ∫ x in a..b, (x - a) * (b - x) = (b - a) ^ 3 / 6 := by
  let F : ℝ → ℝ := fun x => (b - a) / 2 * (x - a) ^ 2 - (x - a) ^ 3 / 3
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt F ((x - a) * (b - x)) x := by
    intro x _
    have ht : HasDerivAt (fun t : ℝ => t - a) 1 x := by
      simpa using (hasDerivAt_id x).sub_const a
    have h1 : HasDerivAt (fun t : ℝ => (b - a) / 2 * (t - a) ^ 2) ((b - a) * (x - a)) x := by
      convert (ht.pow 2).const_mul ((b - a) / 2) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ => (t - a) ^ 3 / 3) ((x - a) ^ 2) x := by
      convert (ht.pow 3).div_const 3 using 1
      ring
    convert h1.sub h2 using 1
    ring
  have hint : IntervalIntegrable (fun x => (x - a) * (b - x)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp [F]
  ring

theorem integral_trapezoid_bounds {g g' g'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hd1 : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x)
    (hd2 : ∀ x ∈ Set.Ioo a b, HasDerivAt g' (g'' x) x)
    (hM : ∀ x ∈ Set.Ioo a b, |g'' x| ≤ M) :
    (b - a) / 2 * (g a + g b) - M * (b - a) ^ 3 / 12 ≤ ∫ x in a..b, g x ∧
    ∫ x in a..b, g x ≤ (b - a) / 2 * (g a + g b) + M * (b - a) ^ 3 / 12 := by
  have hlo_pt := chord_lower_of_secondDeriv_le hab hcont hd1 hd2 fun x hx => (abs_le.mp (hM x hx)).2
  have hhi_pt := chord_upper_of_secondDeriv_ge hab hcont hd1 hd2 fun x hx => (abs_le.mp (hM x hx)).1
  have hig : IntervalIntegrable g volume a b := hcont.intervalIntegrable_of_Icc hab.le
  have hic : IntervalIntegrable (chord g a b) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    unfold chord
    fun_prop
  have hib : IntervalIntegrable (fun x => (M / 2) * ((x - a) * (b - x))) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    fun_prop
  have hI1 : ∫ x in a..b, (chord g a b x - (M / 2) * ((x - a) * (b - x))) =
      (b - a) / 2 * (g a + g b) - M * (b - a) ^ 3 / 12 := by
    rw [intervalIntegral.integral_sub hic hib, intervalIntegral.integral_const_mul,
      integral_chord hab, integral_quad_bubble]
    ring
  have hI2 : ∫ x in a..b, (chord g a b x + (M / 2) * ((x - a) * (b - x))) =
      (b - a) / 2 * (g a + g b) + M * (b - a) ^ 3 / 12 := by
    rw [intervalIntegral.integral_add hic hib, intervalIntegral.integral_const_mul,
      integral_chord hab, integral_quad_bubble]
    ring
  constructor
  · rw [← hI1]
    refine intervalIntegral.integral_mono_on hab.le (hic.sub hib) hig fun x hx => ?_
    have h := hlo_pt x hx
    linarith
  · rw [← hI2]
    refine intervalIntegral.integral_mono_on hab.le hig (hic.add hib) fun x hx => ?_
    have h := hhi_pt x hx
    linarith

/-! ### 2. Normalized sieve functions and derivatives -/

/-- Normalized lower sieve function `f(s) = u_f(s) / s`. -/
noncomputable def normf (s : ℝ) : ℝ := BjsBridge.u_f s / s

/-- Normalized upper sieve function `F(s) = u_F(s) / s`. -/
noncomputable def normF (s : ℝ) : ℝ := BjsBridge.u_F s / s

/-- First derivative of `normf` on `(0, 2) ∪ (2, ∞)`. -/
noncomputable def normf' (s : ℝ) : ℝ :=
  if s ≤ 2 then 0 else (normF (s - 1) - normf s) / s

/-- First derivative of `normF` on `(0, ∞)`. -/
noncomputable def normF' (s : ℝ) : ℝ :=
  if s ≤ 3 then -normF s / s else (normf (s - 1) - normF s) / s

/-- Second derivative of `normf` on `(0, 2) ∪ (2, ∞)`. -/
noncomputable def normf'' (s : ℝ) : ℝ :=
  if s ≤ 2 then 0 else (normF' (s - 1) - 2 * normf' s) / s

/-- Second derivative of `normF` on `(0, 3) ∪ (3, ∞)`. -/
noncomputable def normF'' (s : ℝ) : ℝ :=
  if s ≤ 3 then 2 / s ^ 3 else (normf' (s - 1) - 2 * normF' s) / s

theorem normf_le_two {s : ℝ} (hs : s ≤ 2) : normf s = 0 := by
  unfold normf
  rw [BjsBridge.u_f_le_two hs, zero_div]

theorem normF_on_zero_three {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : normF s = 1 / s := by
  unfold normF
  rw [BjsBridge.u_F_on_zero_three hs0 hs3]

theorem normf_continuousOn : ContinuousOn normf (Set.Ioi 0) :=
  BjsBridge.u_f_continuousOn.div continuousOn_id fun _ hx => ne_of_gt hx

theorem normF_continuousOn : ContinuousOn normF (Set.Ioi 0) :=
  BjsBridge.u_F_continuousOn.div continuousOn_id fun _ hx => ne_of_gt hx

theorem normf_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ normf s :=
  div_nonneg (BjsBridge.u_f_nonneg s) hs.le

theorem normF_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ normF s :=
  div_nonneg (BjsBridge.u_F_nonneg hs) hs.le

theorem normf_le_one {s : ℝ} (hs : 1 ≤ s) : normf s ≤ 1 := by
  unfold normf
  rw [div_le_one (by linarith)]
  exact BjsBridge.u_f_le_self hs

theorem normF_le_one {s : ℝ} (hs : 1 ≤ s) : normF s ≤ 1 := by
  unfold normF
  rw [div_le_one (by linarith)]
  exact BjsBridge.u_F_le_self hs

theorem normF'_eq_delay {s : ℝ} (_hs : 1 < s) :
    normF' s = (normf (s - 1) - normF s) / s := by
  unfold normF'
  split_ifs with h3
  · rw [normf_le_two (by linarith), zero_sub]
  · rfl

theorem hasDerivAt_u_f {s : ℝ} (hs : 2 < s) :
    HasDerivAt BjsBridge.u_f (normF (s - 1)) s := by
  have hsub_cont : ContinuousOn (fun t => normF (t - 1)) (Set.Ioi 1) := by
    refine normF_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun t ht => ?_
    exact show 0 < t - 1 by linarith [Set.mem_Ioi.mp ht]
  have hi : IntervalIntegrable (fun t => normF (t - 1)) volume 2 s := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hsub_cont.mono fun t ht => ?_
    rw [Set.uIcc_of_le hs.le] at ht
    exact show 1 < t by linarith [ht.1]
  have hca : ContinuousAt (fun t => normF (t - 1)) s :=
    hsub_cont.continuousAt (Ioi_mem_nhds (by linarith : (1 : ℝ) < s))
  have hmeas : StronglyMeasurableAtFilter (fun t => normF (t - 1)) (𝓝 s) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hsub_cont s (show (1 : ℝ) < s by linarith)
  have hI := intervalIntegral.integral_hasDerivAt_right hi hmeas hca
  refine hI.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  have hx2 : 2 < x := hx
  have heq := BjsBridge.u_f_integral_eq (a := 2) le_rfl hx2.le
  rw [BjsBridge.u_f_le_two le_rfl, sub_zero] at heq
  exact heq

theorem hasDerivAt_u_F {s : ℝ} (hs : 0 < s) :
    HasDerivAt BjsBridge.u_F (if s ≤ 3 then 0 else normf (s - 1)) s := by
  by_cases h3 : s < 3
  · have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const s 1
    have hres : HasDerivAt BjsBridge.u_F 0 s := by
      refine hconst.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs h3] with x hx
      exact BjsBridge.u_F_on_zero_three hx.1 hx.2.le
    simpa [h3.le] using hres
  · have hs2 : 2 < s := by linarith
    have hsub_cont : ContinuousOn (fun t => normf (t - 1)) (Set.Ioi 1) := by
      refine normf_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun t ht => ?_
      exact show 0 < t - 1 by linarith [Set.mem_Ioi.mp ht]
    have hi : IntervalIntegrable (fun t => normf (t - 1)) volume 2 s := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hsub_cont.mono fun t ht => ?_
      rw [Set.uIcc_of_le hs2.le] at ht
      exact show 1 < t by linarith [ht.1]
    have hca : ContinuousAt (fun t => normf (t - 1)) s :=
      hsub_cont.continuousAt (Ioi_mem_nhds (by linarith : (1 : ℝ) < s))
    have hmeas : StronglyMeasurableAtFilter (fun t => normf (t - 1)) (𝓝 s) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hsub_cont s (show (1 : ℝ) < s by linarith)
    have hI := (intervalIntegral.integral_hasDerivAt_right hi hmeas hca).const_add (1 : ℝ)
    have hF2 : BjsBridge.u_F 2 = 1 := BjsBridge.u_F_on_zero_three (by norm_num) (by norm_num)
    have hres : HasDerivAt BjsBridge.u_F (normf (s - 1)) s := by
      refine hI.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs2] with x hx
      have hx2 : 2 < x := hx
      have heq := BjsBridge.u_F_integral_eq (a := 2) le_rfl hx2.le
      rw [hF2] at heq
      change BjsBridge.u_F x - 1 = ∫ t in (2 : ℝ)..x, normf (t - 1) at heq
      linarith
    by_cases hs3 : s ≤ 3
    · have hf0 : normf (s - 1) = 0 := normf_le_two (by linarith)
      simpa [hs3, hf0] using hres
    · simpa [hs3] using hres

theorem hasDerivAt_normf_of_lt_two {s : ℝ} (hs2 : s < 2) :
    HasDerivAt normf (normf' s) s := by
  have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
  have hres : HasDerivAt normf 0 s := by
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs2] with x hx
    exact normf_le_two (Set.mem_Iio.mp hx).le
  simpa [normf', hs2.le] using hres

theorem hasDerivAt_normf_of_gt_two {s : ℝ} (hs2 : 2 < s) :
    HasDerivAt normf (normf' s) s := by
  have hs0 : s ≠ 0 := by linarith
  have hd := (hasDerivAt_u_f hs2).div (hasDerivAt_id s) hs0
  convert hd using 1
  · ext x; rfl
  · unfold normf' normf
    have hnot : ¬ s ≤ 2 := not_le.mpr hs2
    simp only [hnot, ite_false, id_eq]
    field_simp [hs0]

theorem hasDerivAt_normF {s : ℝ} (hs : 0 < s) :
    HasDerivAt normF (normF' s) s := by
  have hs0 : s ≠ 0 := hs.ne'
  have hd := (hasDerivAt_u_F hs).div (hasDerivAt_id s) hs0
  convert hd using 1
  · ext x; rfl
  · unfold normF' normF
    split_ifs
    · simp only [id_eq]; field_simp [hs0]; ring
    · simp only [id_eq]; field_simp [hs0]

theorem hasDerivAt_normf'_of_lt_two {s : ℝ} (hs2 : s < 2) :
    HasDerivAt normf' (normf'' s) s := by
  have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
  have hres : HasDerivAt normf' 0 s := by
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs2] with x hx
    have hx2 : x < 2 := hx
    simp [normf', hx2.le]
  simpa [normf'', hs2.le] using hres

theorem hasDerivAt_normf'_of_gt_two {s : ℝ} (hs2 : 2 < s) :
    HasDerivAt normf' (normf'' s) s := by
  have hs0 : s ≠ 0 := by linarith
  have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 s := by
    simpa using (hasDerivAt_id s).sub_const (1 : ℝ)
  have hF : HasDerivAt (fun x : ℝ => normF (x - 1)) (normF' (s - 1)) s := by
    convert (hasDerivAt_normF (by linarith : 0 < s - 1)).comp s hsub using 1
    · rfl
    · ring
  have hf := hasDerivAt_normf_of_gt_two hs2
  have hq : HasDerivAt (fun x : ℝ => (normF (x - 1) - normf x) / x)
      (((normF' (s - 1) - normf' s) * s - (normF (s - 1) - normf s) * 1) / s ^ 2) s := by
    convert (hF.sub hf).div (hasDerivAt_id s) hs0 using 1
    · ext x; rfl
    · simp only [Pi.sub_apply, id_eq]
  have hev : normf' =ᶠ[𝓝 s] (fun x => (normF (x - 1) - normf x) / x) := by
    filter_upwards [Ioi_mem_nhds hs2] with x hx
    have hx2 : 2 < x := hx
    simp [normf', not_le.mpr hx2]
  have hd := hq.congr_of_eventuallyEq hev
  convert hd using 1
  have hnot : ¬ s ≤ 2 := not_le.mpr hs2
  unfold normf''
  simp only [hnot, ite_false]
  have hfp : normf' s = (normF (s - 1) - normf s) / s := by simp [normf', hnot]
  rw [hfp]
  field_simp [hs0]
  ring

theorem hasDerivAt_normF'_of_lt_three {s : ℝ} (hs0 : 0 < s) (hs3 : s < 3) :
    HasDerivAt normF' (normF'' s) s := by
  have hne : s ≠ 0 := hs0.ne'
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    convert (hasDerivAt_id s).pow 2 using 1
    · rfl
    · simp
  have hinv : HasDerivAt (fun x : ℝ => -(1 / x ^ 2)) (2 / s ^ 3) s := by
    have hd := (hsq.inv (pow_ne_zero 2 hne)).neg
    convert hd using 1
    · ext x; simp [one_div]
    · field_simp [hne]
  have hev : normF' =ᶠ[𝓝 s] (fun x => -(1 / x ^ 2)) := by
    filter_upwards [Ioo_mem_nhds hs0 hs3] with x hx
    simp only [normF', hx.2.le, ite_true]
    rw [normF_on_zero_three hx.1 hx.2.le]
    have hx0 : x ≠ 0 := hx.1.ne'
    field_simp [hx0]
  have hd := hinv.congr_of_eventuallyEq hev
  simpa [normF'', hs3.le] using hd

theorem hasDerivAt_normF'_of_gt_three {s : ℝ} (hs3 : 3 < s) :
    HasDerivAt normF' (normF'' s) s := by
  have hs0 : s ≠ 0 := by linarith
  have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 s := by
    simpa using (hasDerivAt_id s).sub_const (1 : ℝ)
  have hf : HasDerivAt (fun x : ℝ => normf (x - 1)) (normf' (s - 1)) s := by
    convert (hasDerivAt_normf_of_gt_two (by linarith : 2 < s - 1)).comp s hsub using 1
    · rfl
    · ring
  have hF := hasDerivAt_normF (by linarith : 0 < s)
  have hq : HasDerivAt (fun x : ℝ => (normf (x - 1) - normF x) / x)
      (((normf' (s - 1) - normF' s) * s - (normf (s - 1) - normF s) * 1) / s ^ 2) s := by
    convert (hf.sub hF).div (hasDerivAt_id s) hs0 using 1
    · ext x; rfl
    · simp only [Pi.sub_apply, id_eq]
  have hev : normF' =ᶠ[𝓝 s] (fun x => (normf (x - 1) - normF x) / x) := by
    filter_upwards [Ioi_mem_nhds hs3] with x hx
    have hx3 : 3 < x := hx
    simp [normF', not_le.mpr hx3]
  have hd := hq.congr_of_eventuallyEq hev
  convert hd using 1
  have hnot : ¬ s ≤ 3 := not_le.mpr hs3
  unfold normF''
  simp only [hnot, ite_false]
  have hFp : normF' s = (normf (s - 1) - normF s) / s := by simp [normF', hnot]
  rw [hFp]
  field_simp [hs0]
  ring

theorem continuousOn_normF' : ContinuousOn normF' (Set.Ioi 1) := by
  have hcont : ContinuousOn (fun s => (normf (s - 1) - normF s) / s) (Set.Ioi 1) := by
    refine ContinuousOn.div (ContinuousOn.sub ?_ ?_) continuousOn_id fun s hs => by
      linarith [Set.mem_Ioi.mp hs]
    · exact normf_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun s hs =>
        show 0 < s - 1 by linarith [Set.mem_Ioi.mp hs]
    · exact normF_continuousOn.mono fun s hs => show 0 < s by linarith [Set.mem_Ioi.mp hs]
  exact hcont.congr fun s hs => normF'_eq_delay hs

theorem continuousOn_normf' : ContinuousOn normf' (Set.Ioi 2) := by
  have hcont : ContinuousOn (fun s => (normF (s - 1) - normf s) / s) (Set.Ioi 2) := by
    refine ContinuousOn.div (ContinuousOn.sub ?_ ?_) continuousOn_id fun s hs => by
      linarith [Set.mem_Ioi.mp hs]
    · exact normF_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun s hs =>
        show 0 < s - 1 by linarith [Set.mem_Ioi.mp hs]
    · exact normf_continuousOn.mono fun s hs => show 0 < s by linarith [Set.mem_Ioi.mp hs]
  exact hcont.congr fun s hs => by simp [normf', not_le.mpr (Set.mem_Ioi.mp hs)]

theorem continuousOn_normf'' : ContinuousOn normf'' (Set.Ioi 2) := by
  have hcont : ContinuousOn (fun s => (normF' (s - 1) - 2 * normf' s) / s) (Set.Ioi 2) := by
    refine ContinuousOn.div (ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_normf'))
      continuousOn_id fun s hs => by linarith [Set.mem_Ioi.mp hs]
    exact continuousOn_normF'.comp (continuousOn_id.sub continuousOn_const) fun s hs =>
      show 1 < s - 1 by linarith [Set.mem_Ioi.mp hs]
  exact hcont.congr fun s hs => by simp [normf'', not_le.mpr (Set.mem_Ioi.mp hs)]

theorem continuousOn_normF'' : ContinuousOn normF'' (Set.Ioi 3) := by
  have hcont : ContinuousOn (fun s => (normf' (s - 1) - 2 * normF' s) / s) (Set.Ioi 3) := by
    refine ContinuousOn.div
      (ContinuousOn.sub ?_ (continuousOn_const.mul (continuousOn_normF'.mono fun s hs =>
        show 1 < s by linarith [Set.mem_Ioi.mp hs])))
      continuousOn_id fun s hs => by linarith [Set.mem_Ioi.mp hs]
    exact continuousOn_normf'.comp (continuousOn_id.sub continuousOn_const) fun s hs =>
      show 2 < s - 1 by linarith [Set.mem_Ioi.mp hs]
  exact hcont.congr fun s hs => by simp [normF'', not_le.mpr (Set.mem_Ioi.mp hs)]

theorem abs_normf'_le_half {s : ℝ} (hs : 2 < s) : |normf' s| ≤ 1 / 2 := by
  have hnot : ¬ s ≤ 2 := not_le.mpr hs
  simp only [normf', hnot, ite_false]
  have hF0 : 0 ≤ normF (s - 1) := normF_nonneg (by linarith)
  have hF1 : normF (s - 1) ≤ 1 := normF_le_one (by linarith)
  have hf0 : 0 ≤ normf s := normf_nonneg (by linarith)
  have hf1 : normf s ≤ 1 := normf_le_one (by linarith)
  rw [abs_div, abs_of_pos (by linarith : 0 < s)]
  have hnum : |normF (s - 1) - normf s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |normF (s - 1) - normf s| / s ≤ 1 / s := div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs.le

theorem abs_normF'_le_one {s : ℝ} (hs : 1 < s) : |normF' s| ≤ 1 := by
  unfold normF'
  split_ifs with h3
  · rw [normF_on_zero_three (by linarith) h3]
    have hs_pos : 0 < s := by linarith
    have hsq : (1 : ℝ) ≤ s ^ 2 := by nlinarith
    have heq : -(1 / s) / s = -(1 / s ^ 2) := by field_simp [hs_pos.ne']
    rw [heq, abs_neg, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ hsq (by positivity)
  · have h3s : 3 < s := lt_of_not_ge h3
    have hf0 : 0 ≤ normf (s - 1) := normf_nonneg (by linarith)
    have hf1 : normf (s - 1) ≤ 1 := normf_le_one (by linarith)
    have hF0 : 0 ≤ normF s := normF_nonneg (by linarith)
    have hF1 : normF s ≤ 1 := normF_le_one (by linarith)
    rw [abs_div, abs_of_pos (by linarith : 0 < s)]
    have hnum : |normf (s - 1) - normF s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |normf (s - 1) - normF s| / s ≤ 1 / s := div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)

theorem abs_normf''_le_five {s : ℝ} (_hs1 : 1 < s) (hs2 : s ≠ 2) : |normf'' s| ≤ 5 := by
  rcases lt_or_gt_of_ne hs2 with hlt | hgt
  · simp [normf'', hlt.le]
  · have hnot : ¬ s ≤ 2 := not_le.mpr hgt
    simp only [normf'', hnot, ite_false]
    have h1 := abs_normF'_le_one (by linarith : 1 < s - 1)
    have h2 := abs_normf'_le_half hgt
    rw [abs_div, abs_of_pos (by linarith : 0 < s)]
    have hnum : |normF' (s - 1) - 2 * normf' s| ≤ 2 := by
      have ht := abs_sub (normF' (s - 1)) (2 * normf' s)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
      linarith
    calc |normF' (s - 1) - 2 * normf' s| / s ≤ 2 / s :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ 2 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hgt.le
      _ ≤ 5 := by norm_num

theorem abs_normF''_le_five {s : ℝ} (hs1 : 1 < s) (hs3 : s ≠ 3) : |normF'' s| ≤ 5 := by
  rcases lt_or_gt_of_ne hs3 with hlt | hgt
  · simp only [normF'', hlt.le, ite_true]
    rw [abs_of_pos (by positivity)]
    have hpow : (1 : ℝ) ≤ s ^ 3 := by nlinarith [sq_nonneg s]
    calc (2 : ℝ) / s ^ 3 ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
      _ ≤ 5 := by norm_num
  · have hnot : ¬ s ≤ 3 := not_le.mpr hgt
    simp only [normF'', hnot, ite_false]
    have h1 := abs_normf'_le_half (by linarith : 2 < s - 1)
    have h2 := abs_normF'_le_one (by linarith : 1 < s)
    rw [abs_div, abs_of_pos (by linarith : 0 < s)]
    have hnum : |normf' (s - 1) - 2 * normF' s| ≤ 5 / 2 := by
      have ht := abs_sub (normf' (s - 1)) (2 * normF' s)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
      linarith
    calc |normf' (s - 1) - 2 * normF' s| / s ≤ (5 / 2) / s :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ (5 / 2) / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hgt.le
      _ ≤ 5 := by norm_num

/-! ### 3. DDE mesh enclosure for `1 ≤ i ≤ 1512` -/

theorem floorQ_le_div (x : ℤ) {d : ℕ} (hd : 0 < d) :
    (ChenCoarse.floorQ x d : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
  unfold ChenCoarse.floorQ
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrem : 0 ≤ x % (d : ℤ) := Int.emod_nonneg x hdZ
  have hmul : (d : ℤ) * (x / (d : ℤ)) ≤ x := by linarith [Int.mul_ediv_add_emod x (d : ℤ)]
  have hmulR : (d : ℝ) * ((x / (d : ℤ) : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmul
  rw [le_div_iff₀ hdR]
  linarith

theorem div_le_ceilQ (x : ℤ) {d : ℕ} (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) ≤ (ChenCoarse.ceilQ x d : ℝ) := by
  unfold ChenCoarse.ceilQ
  have h := floorQ_le_div (-x) hd
  unfold ChenCoarse.floorQ at h
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

private lemma mesh_trapezoid_normF {m : ℕ} (hm : 189 ≤ m) :
    let a : ℝ := (m : ℝ) / 189
    let b : ℝ := ((m + 1 : ℕ) : ℝ) / 189
    (1 / (2 * 189 : ℝ)) * (normF a + normF b) - 5 / (12 * 189 ^ 3 : ℝ) ≤ ∫ r in a..b, normF r ∧
    ∫ r in a..b, normF r ≤ (1 / (2 * 189 : ℝ)) * (normF a + normF b) + 5 / (12 * 189 ^ 3 : ℝ) := by
  dsimp only
  set a : ℝ := (m : ℝ) / 189
  set b : ℝ := ((m + 1 : ℕ) : ℝ) / 189
  have hab : a < b := by
    dsimp [a, b]; push_cast; linarith
  have hba : b - a = 1 / 189 := by
    dsimp [a, b]; push_cast; ring
  have ha1 : 1 ≤ a := by
    dsimp [a]
    have : (189 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hno3 : ∀ r ∈ Set.Ioo a b, r ≠ 3 := by
    intro r hr h3
    have h1 : (m : ℝ) < 567 := by
      have : a < 3 := by linarith [hr.1]
      dsimp [a] at this; linarith
    have h2 : 567 < (m : ℝ) + 1 := by
      have : 3 < b := by linarith [hr.2]
      dsimp [b] at this; push_cast at this; linarith
    have hm1 : m < 567 := by exact_mod_cast h1
    have hm2 : 567 < m + 1 := by exact_mod_cast h2
    omega
  have hcont : ContinuousOn normF (Set.Icc a b) :=
    normF_continuousOn.mono fun r hr => show 0 < r by linarith [hr.1]
  have hd1 : ∀ r ∈ Set.Ioo a b, HasDerivAt normF (normF' r) r := fun r hr =>
    hasDerivAt_normF (by linarith [hr.1])
  have hd2 : ∀ r ∈ Set.Ioo a b, HasDerivAt normF' (normF'' r) r := fun r hr => by
    rcases lt_or_gt_of_ne (hno3 r hr) with hlt | hgt
    · exact hasDerivAt_normF'_of_lt_three (by linarith [hr.1]) hlt
    · exact hasDerivAt_normF'_of_gt_three hgt
  have hM : ∀ r ∈ Set.Ioo a b, |normF'' r| ≤ 5 := fun r hr =>
    abs_normF''_le_five (by linarith [hr.1]) (hno3 r hr)
  have ht := integral_trapezoid_bounds hab hcont hd1 hd2 hM
  rw [hba] at ht
  constructor <;> linarith [ht.1, ht.2]

private lemma mesh_trapezoid_normf {m : ℕ} (hm : 189 ≤ m) :
    let a : ℝ := (m : ℝ) / 189
    let b : ℝ := ((m + 1 : ℕ) : ℝ) / 189
    (1 / (2 * 189 : ℝ)) * (normf a + normf b) - 5 / (12 * 189 ^ 3 : ℝ) ≤ ∫ r in a..b, normf r ∧
    ∫ r in a..b, normf r ≤ (1 / (2 * 189 : ℝ)) * (normf a + normf b) + 5 / (12 * 189 ^ 3 : ℝ) := by
  dsimp only
  set a : ℝ := (m : ℝ) / 189
  set b : ℝ := ((m + 1 : ℕ) : ℝ) / 189
  have hab : a < b := by
    dsimp [a, b]; push_cast; linarith
  have hba : b - a = 1 / 189 := by
    dsimp [a, b]; push_cast; ring
  have ha1 : 1 ≤ a := by
    dsimp [a]
    have : (189 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hno2 : ∀ r ∈ Set.Ioo a b, r ≠ 2 := by
    intro r hr h2
    have h1 : (m : ℝ) < 378 := by
      have : a < 2 := by linarith [hr.1]
      dsimp [a] at this; linarith
    have h2' : 378 < (m : ℝ) + 1 := by
      have : 2 < b := by linarith [hr.2]
      dsimp [b] at this; push_cast at this; linarith
    have hm1 : m < 378 := by exact_mod_cast h1
    have hm2 : 378 < m + 1 := by exact_mod_cast h2'
    omega
  have hcont : ContinuousOn normf (Set.Icc a b) :=
    normf_continuousOn.mono fun r hr => show 0 < r by linarith [hr.1]
  have hd1 : ∀ r ∈ Set.Ioo a b, HasDerivAt normf (normf' r) r := fun r hr => by
    rcases lt_or_gt_of_ne (hno2 r hr) with hlt | hgt
    · exact hasDerivAt_normf_of_lt_two hlt
    · exact hasDerivAt_normf_of_gt_two hgt
  have hd2 : ∀ r ∈ Set.Ioo a b, HasDerivAt normf' (normf'' r) r := fun r hr => by
    rcases lt_or_gt_of_ne (hno2 r hr) with hlt | hgt
    · exact hasDerivAt_normf'_of_lt_two hlt
    · exact hasDerivAt_normf'_of_gt_two hgt
  have hM : ∀ r ∈ Set.Ioo a b, |normf'' r| ≤ 5 := fun r hr =>
    abs_normf''_le_five (by linarith [hr.1]) (hno2 r hr)
  have ht := integral_trapezoid_bounds hab hcont hd1 hd2 hM
  rw [hba] at ht
  constructor <;> linarith [ht.1, ht.2]

private lemma eqState_true_eq {a b : ChenCoarse.UPair} (h : ChenCoarse.eqState a b = true) :
    a = b := by
  rcases a with ⟨fl1, fu1, Fl1, Fu1⟩
  rcases b with ⟨fl2, fu2, Fl2, Fu2⟩
  unfold ChenCoarse.eqState at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  subst h1; subst h2; subst h3; subst h4; rfl

private lemma next_floor_div_le (m : ℕ) (hm : 0 < m) (x y : ℤ) :
    (ChenCoarse.floorQ
      (((6 * 189 ^ 3 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * x + (m : ℤ) * y) -
        5 * (ChenCoarse.precision : ℤ) * (m : ℤ) * ((m : ℤ) + 1))
      (12 * 189 ^ 3 * m * (m + 1)) : ℝ) / (ChenCoarse.precision : ℝ) ≤
      (1 / (2 * 189 : ℝ)) *
        (((x : ℝ) / (ChenCoarse.precision : ℝ)) / ((m : ℝ) / 189) +
         ((y : ℝ) / (ChenCoarse.precision : ℝ)) / (((m + 1 : ℕ) : ℝ) / 189)) -
      5 / (12 * 189 ^ 3 : ℝ) := by
  have hden_pos : 0 < 12 * 189 ^ 3 * m * (m + 1) := by positivity
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hfl := floorQ_le_div
    (((6 * 189 ^ 3 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * x + (m : ℤ) * y) -
      5 * (ChenCoarse.precision : ℤ) * (m : ℤ) * ((m : ℤ) + 1)) hden_pos
  have hdiv := div_le_div_of_nonneg_right hfl hP.le
  have halg :
      ((((6 * 189 ^ 3 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * x + (m : ℤ) * y) -
          5 * (ChenCoarse.precision : ℤ) * (m : ℤ) * ((m : ℤ) + 1) : ℤ) : ℝ) /
        ((12 * 189 ^ 3 * m * (m + 1) : ℕ) : ℝ) / (ChenCoarse.precision : ℝ) =
      (1 / (2 * 189 : ℝ)) *
        (((x : ℝ) / (ChenCoarse.precision : ℝ)) / ((m : ℝ) / 189) +
         ((y : ℝ) / (ChenCoarse.precision : ℝ)) / (((m + 1 : ℕ) : ℝ) / 189)) -
        5 / (12 * 189 ^ 3 : ℝ) := by
    push_cast
    field_simp [hP.ne', hm_pos.ne', hm1_pos.ne']
    ring
  linarith

private lemma next_ceil_div_ge (m : ℕ) (hm : 0 < m) (x y : ℤ) :
    (1 / (2 * 189 : ℝ)) *
        (((x : ℝ) / (ChenCoarse.precision : ℝ)) / ((m : ℝ) / 189) +
         ((y : ℝ) / (ChenCoarse.precision : ℝ)) / (((m + 1 : ℕ) : ℝ) / 189)) +
      5 / (12 * 189 ^ 3 : ℝ) ≤
    (ChenCoarse.ceilQ
      (((6 * 189 ^ 3 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * x + (m : ℤ) * y) +
        5 * (ChenCoarse.precision : ℤ) * (m : ℤ) * ((m : ℤ) + 1))
      (12 * 189 ^ 3 * m * (m + 1)) : ℝ) / (ChenCoarse.precision : ℝ) := by
  have hden_pos : 0 < 12 * 189 ^ 3 * m * (m + 1) := by positivity
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcl := div_le_ceilQ
    (((6 * 189 ^ 3 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * x + (m : ℤ) * y) +
      5 * (ChenCoarse.precision : ℤ) * (m : ℤ) * ((m : ℤ) + 1)) hden_pos
  have hdiv := div_le_div_of_nonneg_right hcl hP.le
  have halg :
      ((((6 * 189 ^ 3 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * x + (m : ℤ) * y) +
          5 * (ChenCoarse.precision : ℤ) * (m : ℤ) * ((m : ℤ) + 1) : ℤ) : ℝ) /
        ((12 * 189 ^ 3 * m * (m + 1) : ℕ) : ℝ) / (ChenCoarse.precision : ℝ) =
      (1 / (2 * 189 : ℝ)) *
        (((x : ℝ) / (ChenCoarse.precision : ℝ)) / ((m : ℝ) / 189) +
         ((y : ℝ) / (ChenCoarse.precision : ℝ)) / (((m + 1 : ℕ) : ℝ) / 189)) +
        5 / (12 * 189 ^ 3 : ℝ) := by
    push_cast
    field_simp [hP.ne', hm_pos.ne', hm1_pos.ne']
    ring
  linarith

/-- Exact DDE mesh enclosure on all grid nodes `i / 189` for `1 ≤ i ≤ 1512`. -/
theorem mesh_enclosure (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 1512) :
    ((ChenCoarse.raw i).fl : ℝ) / (ChenCoarse.precision : ℝ) ≤ BjsBridge.u_f ((i : ℝ) / 189) ∧
    BjsBridge.u_f ((i : ℝ) / 189) ≤ ((ChenCoarse.raw i).fu : ℝ) / (ChenCoarse.precision : ℝ) ∧
    ((ChenCoarse.raw i).Fl : ℝ) / (ChenCoarse.precision : ℝ) ≤ BjsBridge.u_F ((i : ℝ) / 189) ∧
    BjsBridge.u_F ((i : ℝ) / 189) ≤ ((ChenCoarse.raw i).Fu : ℝ) / (ChenCoarse.precision : ℝ) := by
  induction i using Nat.strong_induction_on with
  | ind n ih =>
    have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by
      unfold ChenCoarse.precision; norm_num
    by_cases hn378 : n ≤ 378
    · rw [ChenCoarse.raw_initial n hn378]
      have hs0 : 0 < (n : ℝ) / 189 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      have hs2 : (n : ℝ) / 189 ≤ 2 := by
        have : (n : ℝ) ≤ 378 := by exact_mod_cast hn378
        linarith
      rw [BjsBridge.u_f_le_two hs2, BjsBridge.u_F_on_zero_three hs0 (by linarith)]
      have hdiv : (ChenCoarse.precision : ℝ) / (ChenCoarse.precision : ℝ) = 1 := div_self hP.ne'
      simp [hdiv]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hk_ge : 378 ≤ k := by omega
      have hk_lt : k < 1512 := by omega
      have hok := eqState_true_eq (ChenCoarse.allSteps k hk_ge hk_lt)
      set m : ℕ := k - 189
      have hm_ge : 189 ≤ m := by omega
      have ih_k := ih k (by omega) (by omega) (by omega)
      have ih_l := ih m (by omega) (by omega) (by omega)
      have ih_r := ih (m + 1) (by omega) (by omega) (by omega)
      have hk2 : (2 : ℝ) ≤ (k : ℝ) / 189 := by
        have : (378 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        linarith
      have hkle : (k : ℝ) / 189 ≤ ((k + 1 : ℕ) : ℝ) / 189 := by push_cast; linarith
      have hshift_sub : (k : ℝ) / 189 - 1 = (m : ℝ) / 189 := by
        have hmk : (m : ℝ) = (k : ℝ) - 189 := by
          have : m + 189 = k := by omega
          have hR : (m : ℝ) + 189 = (k : ℝ) := by exact_mod_cast this
          linarith
        rw [hmk]; ring
      have hshift_sub2 : ((k + 1 : ℕ) : ℝ) / 189 - 1 = ((m + 1 : ℕ) : ℝ) / 189 := by
        have hmk : (m : ℝ) = (k : ℝ) - 189 := by
          have : m + 189 = k := by omega
          have hR : (m : ℝ) + 189 = (k : ℝ) := by exact_mod_cast this
          linarith
        push_cast; rw [hmk]; ring
      have hIf := BjsBridge.u_f_integral_eq hk2 hkle
      have hIf_shift : ∫ t in ((k : ℝ) / 189)..(((k + 1 : ℕ) : ℝ) / 189), BjsBridge.u_F (t - 1) / (t - 1) =
          ∫ r in ((m : ℝ) / 189)..(((m + 1 : ℕ) : ℝ) / 189), normF r := by
        have hs := intervalIntegral.integral_comp_sub_right normF (1 : ℝ)
          (a := (k : ℝ) / 189) (b := ((k + 1 : ℕ) : ℝ) / 189)
        rw [hshift_sub, hshift_sub2] at hs
        exact hs
      rw [hIf_shift] at hIf
      have htrapF := mesh_trapezoid_normF hm_ge
      have hfl_bound : ((ChenCoarse.raw (k + 1)).fl : ℝ) / (ChenCoarse.precision : ℝ) ≤
          BjsBridge.u_f (((k + 1 : ℕ) : ℝ) / 189) := by
        have hfl_eq : (ChenCoarse.raw (k + 1)).fl =
            (ChenCoarse.raw k).fl +
            ChenCoarse.floorQ
              (((6 * 189 ^ 3 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * (ChenCoarse.raw m).Fl +
                (m : ℤ) * (ChenCoarse.raw (m + 1)).Fl) -
                5 * (ChenCoarse.precision : ℤ) * (m : ℤ) * ((m : ℤ) + 1))
              (12 * 189 ^ 3 * m * (m + 1)) := by
          rw [hok]; rfl
        rw [hfl_eq, Int.cast_add, add_div]
        have hdiv_le := next_floor_div_le m (by omega) (ChenCoarse.raw m).Fl (ChenCoarse.raw (m + 1)).Fl
        have hmono1 : (((ChenCoarse.raw m).Fl : ℝ) / (ChenCoarse.precision : ℝ)) / ((m : ℝ) / 189) ≤
            normF ((m : ℝ) / 189) :=
          div_le_div_of_nonneg_right ih_l.2.2.1 (by positivity)
        have hmono2 : (((ChenCoarse.raw (m + 1)).Fl : ℝ) / (ChenCoarse.precision : ℝ)) /
              (((m + 1 : ℕ) : ℝ) / 189) ≤ normF (((m + 1 : ℕ) : ℝ) / 189) :=
          div_le_div_of_nonneg_right ih_r.2.2.1 (by positivity)
        linarith [ih_k.1, hIf, htrapF.1, hdiv_le, hmono1, hmono2]
      have hfu_bound : BjsBridge.u_f (((k + 1 : ℕ) : ℝ) / 189) ≤
          ((ChenCoarse.raw (k + 1)).fu : ℝ) / (ChenCoarse.precision : ℝ) := by
        have hfu_eq : (ChenCoarse.raw (k + 1)).fu =
            (ChenCoarse.raw k).fu +
            ChenCoarse.ceilQ
              (((6 * 189 ^ 3 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * (ChenCoarse.raw m).Fu +
                (m : ℤ) * (ChenCoarse.raw (m + 1)).Fu) +
                5 * (ChenCoarse.precision : ℤ) * (m : ℤ) * ((m : ℤ) + 1))
              (12 * 189 ^ 3 * m * (m + 1)) := by
          rw [hok]; rfl
        rw [hfu_eq, Int.cast_add, add_div]
        have hdiv_ge := next_ceil_div_ge m (by omega) (ChenCoarse.raw m).Fu (ChenCoarse.raw (m + 1)).Fu
        have hmono1 : normF ((m : ℝ) / 189) ≤
            (((ChenCoarse.raw m).Fu : ℝ) / (ChenCoarse.precision : ℝ)) / ((m : ℝ) / 189) :=
          div_le_div_of_nonneg_right ih_l.2.2.2 (by positivity)
        have hmono2 : normF (((m + 1 : ℕ) : ℝ) / 189) ≤
            (((ChenCoarse.raw (m + 1)).Fu : ℝ) / (ChenCoarse.precision : ℝ)) /
              (((m + 1 : ℕ) : ℝ) / 189) :=
          div_le_div_of_nonneg_right ih_r.2.2.2 (by positivity)
        linarith [ih_k.2.1, hIf, htrapF.2, hdiv_ge, hmono1, hmono2]
      have hF_bounds :
          ((ChenCoarse.raw (k + 1)).Fl : ℝ) / (ChenCoarse.precision : ℝ) ≤
            BjsBridge.u_F (((k + 1 : ℕ) : ℝ) / 189) ∧
          BjsBridge.u_F (((k + 1 : ℕ) : ℝ) / 189) ≤
            ((ChenCoarse.raw (k + 1)).Fu : ℝ) / (ChenCoarse.precision : ℝ) := by
        by_cases hk567 : 3 * 189 ≤ k
        · have hIF := BjsBridge.u_F_integral_eq hk2 hkle
          have hIF_shift : ∫ t in ((k : ℝ) / 189)..(((k + 1 : ℕ) : ℝ) / 189),
                BjsBridge.u_f (t - 1) / (t - 1) =
              ∫ r in ((m : ℝ) / 189)..(((m + 1 : ℕ) : ℝ) / 189), normf r := by
            have hs := intervalIntegral.integral_comp_sub_right normf (1 : ℝ)
              (a := (k : ℝ) / 189) (b := ((k + 1 : ℕ) : ℝ) / 189)
            rw [hshift_sub, hshift_sub2] at hs
            exact hs
          rw [hIF_shift] at hIF
          have htrapf := mesh_trapezoid_normf hm_ge
          constructor
          · have hFl_eq : (ChenCoarse.raw (k + 1)).Fl =
                (ChenCoarse.raw k).Fl +
                ChenCoarse.floorQ
                  (((6 * 189 ^ 3 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * (ChenCoarse.raw m).fl +
                    (m : ℤ) * (ChenCoarse.raw (m + 1)).fl) -
                    5 * (ChenCoarse.precision : ℤ) * (m : ℤ) * ((m : ℤ) + 1))
                  (12 * 189 ^ 3 * m * (m + 1)) := by
              rw [hok]; unfold ChenCoarse.next; simp only [hk567, ite_true]; rfl
            rw [hFl_eq, Int.cast_add, add_div]
            have hdiv_le := next_floor_div_le m (by omega) (ChenCoarse.raw m).fl (ChenCoarse.raw (m + 1)).fl
            have hmono1 : (((ChenCoarse.raw m).fl : ℝ) / (ChenCoarse.precision : ℝ)) / ((m : ℝ) / 189) ≤
                normf ((m : ℝ) / 189) :=
              div_le_div_of_nonneg_right ih_l.1 (by positivity)
            have hmono2 : (((ChenCoarse.raw (m + 1)).fl : ℝ) / (ChenCoarse.precision : ℝ)) /
                  (((m + 1 : ℕ) : ℝ) / 189) ≤ normf (((m + 1 : ℕ) : ℝ) / 189) :=
              div_le_div_of_nonneg_right ih_r.1 (by positivity)
            linarith [ih_k.2.2.1, hIF, htrapf.1, hdiv_le, hmono1, hmono2]
          · have hFu_eq : (ChenCoarse.raw (k + 1)).Fu =
                (ChenCoarse.raw k).Fu +
                ChenCoarse.ceilQ
                  (((6 * 189 ^ 3 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * (ChenCoarse.raw m).fu +
                    (m : ℤ) * (ChenCoarse.raw (m + 1)).fu) +
                    5 * (ChenCoarse.precision : ℤ) * (m : ℤ) * ((m : ℤ) + 1))
                  (12 * 189 ^ 3 * m * (m + 1)) := by
              rw [hok]; unfold ChenCoarse.next; simp only [hk567, ite_true]; rfl
            rw [hFu_eq, Int.cast_add, add_div]
            have hdiv_ge := next_ceil_div_ge m (by omega) (ChenCoarse.raw m).fu (ChenCoarse.raw (m + 1)).fu
            have hmono1 : normf ((m : ℝ) / 189) ≤
                (((ChenCoarse.raw m).fu : ℝ) / (ChenCoarse.precision : ℝ)) / ((m : ℝ) / 189) :=
              div_le_div_of_nonneg_right ih_l.2.1 (by positivity)
            have hmono2 : normf (((m + 1 : ℕ) : ℝ) / 189) ≤
                (((ChenCoarse.raw (m + 1)).fu : ℝ) / (ChenCoarse.precision : ℝ)) /
                  (((m + 1 : ℕ) : ℝ) / 189) :=
              div_le_div_of_nonneg_right ih_r.2.1 (by positivity)
            linarith [ih_k.2.2.2, hIF, htrapf.2, hdiv_ge, hmono1, hmono2]
        · have hk1_le3 : ((k + 1 : ℕ) : ℝ) / 189 ≤ 3 := by
            have : (k + 1 : ℕ) ≤ 567 := by omega
            have hR : ((k + 1 : ℕ) : ℝ) ≤ 567 := by exact_mod_cast this
            linarith
          have hk_le3 : (k : ℝ) / 189 ≤ 3 := by linarith
          rw [BjsBridge.u_F_on_zero_three (by positivity) hk1_le3]
          have hFk := BjsBridge.u_F_on_zero_three (by positivity : 0 < (k : ℝ) / 189) hk_le3
          rw [hok]
          dsimp only [ChenCoarse.next]
          simp only [hk567, ite_false]
          exact ⟨by linarith [ih_k.2.2.1, hFk], by linarith [ih_k.2.2.2, hFk]⟩
      exact ⟨hfl_bound, hfu_bound, hF_bounds.1, hF_bounds.2⟩

/-! ### 4. Curvature guard soundness on `(2, 8)` -/

private lemma div_interval_lower {A s B v x : ℝ} (hA : 0 < A) (hAs : A < s) (hsB : s < B)
    (hvx : v ≤ x) : min (v / A) (v / B) ≤ x / s := by
  have hs : 0 < s := hA.trans hAs
  have hB : 0 < B := hs.trans hsB
  have h1 : v / s ≤ x / s := div_le_div_of_nonneg_right hvx hs.le
  rcases le_total 0 v with hv | hv
  · have h2 : v / B ≤ v / s := div_le_div_of_nonneg_left hv hs hsB.le
    exact (min_le_right _ _).trans (h2.trans h1)
  · have h2 : v / A ≤ v / s := by
      have hneg : 0 ≤ -v := by linarith
      have hpos := div_le_div_of_nonneg_left hneg hA hAs.le
      rw [neg_div, neg_div] at hpos
      linarith
    exact (min_le_left _ _).trans (h2.trans h1)

private lemma div_interval_upper {A s B w x : ℝ} (hA : 0 < A) (hAs : A < s) (hsB : s < B)
    (hxw : x ≤ w) : x / s ≤ max (w / A) (w / B) := by
  have hs : 0 < s := hA.trans hAs
  have hB : 0 < B := hs.trans hsB
  have h1 : x / s ≤ w / s := div_le_div_of_nonneg_right hxw hs.le
  rcases le_total 0 w with hw | hw
  · have h2 : w / s ≤ w / A := div_le_div_of_nonneg_left hw hA hAs.le
    exact (h1.trans h2).trans (le_max_left _ _)
  · have h2 : w / s ≤ w / B := by
      have hneg : 0 ≤ -w := by linarith
      have hpos := div_le_div_of_nonneg_left hneg hs hsB.le
      rw [neg_div, neg_div] at hpos
      linarith
    exact (h1.trans h2).trans (le_max_right _ _)

private lemma mkRat_cast_real (a : ℤ) (b : ℕ) :
    ((mkRat a b : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := by
  rw [Rat.mkRat_eq_div]
  push_cast
  rfl

private lemma norm_cell_bounds {isF : Bool} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 1512)
    {s : ℝ} (hsA : (i : ℝ) / 189 < s) (hsB : s < ((i + 1 : ℕ) : ℝ) / 189) :
    let uLo : ℤ := if isF then (ChenCoarse.raw i).Fl else (ChenCoarse.raw i).fl
    let uHi : ℤ := if isF then (ChenCoarse.raw (i + 1)).Fu else (ChenCoarse.raw (i + 1)).fu
    let g := if isF then normF else normf
    ((uLo : ℝ) / (ChenCoarse.precision : ℝ)) / (((i + 1 : ℕ) : ℝ) / 189) ≤ g s ∧
    g s ≤ ((uHi : ℝ) / (ChenCoarse.precision : ℝ)) / ((i : ℝ) / 189) := by
  dsimp only
  have hA : 0 < (i : ℝ) / 189 := by
    have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    linarith
  have hs : 0 < s := hA.trans hsA
  have hB : 0 < ((i + 1 : ℕ) : ℝ) / 189 := hs.trans hsB
  have hmi := mesh_enclosure i hi1 (by omega)
  have hmi1 := mesh_enclosure (i + 1) (by omega) (by omega)
  cases isF
  · simp only [Bool.false_eq_true, ite_false]
    have huA : BjsBridge.u_f ((i : ℝ) / 189) ≤ BjsBridge.u_f s :=
      BjsBridge.u_f_monotoneOn hA hs hsA.le
    have huB : BjsBridge.u_f s ≤ BjsBridge.u_f (((i + 1 : ℕ) : ℝ) / 189) :=
      BjsBridge.u_f_monotoneOn hs hB hsB.le
    have hlo : ((ChenCoarse.raw i).fl : ℝ) / (ChenCoarse.precision : ℝ) ≤ BjsBridge.u_f s :=
      hmi.1.trans huA
    have hhi : BjsBridge.u_f s ≤ ((ChenCoarse.raw (i + 1)).fu : ℝ) / (ChenCoarse.precision : ℝ) :=
      huB.trans hmi1.2.1
    have hnn : 0 ≤ BjsBridge.u_f s := BjsBridge.u_f_nonneg s
    constructor
    · unfold normf
      rcases le_total 0 (((ChenCoarse.raw i).fl : ℝ) / (ChenCoarse.precision : ℝ)) with h0 | h0
      · exact (div_le_div_of_nonneg_left h0 hs hsB.le).trans (div_le_div_of_nonneg_right hlo hs.le)
      · exact (div_nonpos_of_nonpos_of_nonneg h0 hB.le).trans (div_nonneg hnn hs.le)
    · unfold normf
      exact (div_le_div_of_nonneg_right hhi hs.le).trans
        (div_le_div_of_nonneg_left (hnn.trans hhi) hA hsA.le)
  · simp only [ite_true]
    have huA : BjsBridge.u_F ((i : ℝ) / 189) ≤ BjsBridge.u_F s :=
      BjsBridge.u_F_monotoneOn hA hs hsA.le
    have huB : BjsBridge.u_F s ≤ BjsBridge.u_F (((i + 1 : ℕ) : ℝ) / 189) :=
      BjsBridge.u_F_monotoneOn hs hB hsB.le
    have hlo : ((ChenCoarse.raw i).Fl : ℝ) / (ChenCoarse.precision : ℝ) ≤ BjsBridge.u_F s :=
      hmi.2.2.1.trans huA
    have hhi : BjsBridge.u_F s ≤ ((ChenCoarse.raw (i + 1)).Fu : ℝ) / (ChenCoarse.precision : ℝ) :=
      huB.trans hmi1.2.2.2
    have hnn : 0 ≤ BjsBridge.u_F s := BjsBridge.u_F_nonneg hs
    constructor
    · unfold normF
      rcases le_total 0 (((ChenCoarse.raw i).Fl : ℝ) / (ChenCoarse.precision : ℝ)) with h0 | h0
      · exact (div_le_div_of_nonneg_left h0 hs hsB.le).trans (div_le_div_of_nonneg_right hlo hs.le)
      · exact (div_nonpos_of_nonpos_of_nonneg h0 hB.le).trans (div_nonneg hnn hs.le)
    · unfold normF
      exact (div_le_div_of_nonneg_right hhi hs.le).trans
        (div_le_div_of_nonneg_left (hnn.trans hhi) hA hsA.le)

theorem drange_sound_F {i : ℕ} (hi1 : 189 ≤ i) (hi2 : i < 1512)
    {s : ℝ} (hsA : (i : ℝ) / 189 < s) (hsB : s < ((i + 1 : ℕ) : ℝ) / 189) :
    ((ChenCoarse.drange true i 3).1 : ℝ) ≤ normF' s ∧
    normF' s ≤ ((ChenCoarse.drange true i 3).2 : ℝ) := by
  have hA : 0 < (i : ℝ) / 189 := by
    have : (189 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    linarith
  have hs : 0 < s := hA.trans hsA
  have hB : 0 < ((i + 1 : ℕ) : ℝ) / 189 := hs.trans hsB
  have hY := norm_cell_bounds (isF := true) (by omega) hi2 hsA hsB
  simp only [ite_true] at hY
  unfold ChenCoarse.drange
  simp only [ite_true]
  by_cases hB3 : mkRat ((i + 1 : ℕ) : ℤ) 189 ≤ ((3 : ℕ) : ℚ)
  · simp only [hB3, ite_true]
    have hB3R : ((i + 1 : ℕ) : ℝ) / 189 ≤ 3 := by
      have hq : ((mkRat ((i + 1 : ℕ) : ℤ) 189 : ℚ) : ℝ) ≤ ((3 : ℕ) : ℝ) := by exact_mod_cast hB3
      rw [mkRat_cast_real] at hq
      simpa using hq
    have hs3 : s ≤ 3 := (hsB.trans_le hB3R).le
    simp only [normF', hs3, ite_true]
    rw [Rat.cast_div, Rat.cast_neg, Rat.cast_div, mkRat_cast_real, mkRat_cast_real,
        Rat.cast_div, Rat.cast_neg, Rat.cast_div, mkRat_cast_real, mkRat_cast_real]
    push_cast
    have hFn : 0 ≤ normF s := normF_nonneg hs
    constructor
    · have h1 : normF s / s ≤
          (((ChenCoarse.raw (i + 1)).Fu : ℝ) / (ChenCoarse.precision : ℝ) / ((i : ℝ) / 189)) /
            ((i : ℝ) / 189) :=
        (div_le_div_of_nonneg_right hY.2 hs.le).trans
          (div_le_div_of_nonneg_left (hFn.trans hY.2) hA hsA.le)
      rw [neg_div, neg_div]
      linarith
    · rw [neg_div, neg_div]
      rcases le_total 0 (((ChenCoarse.raw i).Fl : ℝ) / (ChenCoarse.precision : ℝ) /
          (((i + 1 : ℕ) : ℝ) / 189)) with h0 | h0
      · have h1 : (((ChenCoarse.raw i).Fl : ℝ) / (ChenCoarse.precision : ℝ) /
              (((i + 1 : ℕ) : ℝ) / 189)) / (((i + 1 : ℕ) : ℝ) / 189) ≤ normF s / s :=
          (div_le_div_of_nonneg_left h0 hs hsB.le).trans (div_le_div_of_nonneg_right hY.1 hs.le)
        push_cast at h1
        linarith
      · have h1 : (((ChenCoarse.raw i).Fl : ℝ) / (ChenCoarse.precision : ℝ) /
              (((i + 1 : ℕ) : ℝ) / 189)) / (((i + 1 : ℕ) : ℝ) / 189) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h0 hB.le
        have h2 : 0 ≤ normF s / s := div_nonneg hFn hs.le
        push_cast at h1
        linarith
  · simp only [hB3, ite_false]
    have h3B : (3 : ℚ) < mkRat ((i + 1 : ℕ) : ℤ) 189 := lt_of_not_ge hB3
    have hi567 : 567 ≤ i := by
      have hq : (3 : ℚ) < ((i + 1 : ℕ) : ℚ) / 189 := by simpa [Rat.mkRat_eq_div] using h3B
      have hq2 : (567 : ℚ) < ((i + 1 : ℕ) : ℚ) := by linarith
      have hn : 567 < i + 1 := by exact_mod_cast hq2
      omega
    have hs3 : 3 < s := by
      have : (567 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi567
      linarith
    have hnot3 : ¬ s ≤ 3 := not_le.mpr hs3
    simp only [normF', hnot3, ite_false]
    have hsub1 : (i - 189 : ℕ) + 1 = i + 1 - 189 := by omega
    have hA1 : ((i - 189 : ℕ) : ℝ) / 189 = (i : ℝ) / 189 - 1 := by
      have hR : ((i - 189 : ℕ) : ℝ) + 189 = (i : ℝ) := by exact_mod_cast (by omega : i - 189 + 189 = i)
      linarith
    have hB1 : (((i - 189 : ℕ) + 1 : ℕ) : ℝ) / 189 = ((i + 1 : ℕ) : ℝ) / 189 - 1 := by
      push_cast; linarith
    have hZ := norm_cell_bounds (isF := false) (i := i - 189) (by omega) (by omega)
      (s := s - 1) (by rw [hA1]; linarith) (by rw [hB1]; linarith)
    simp only [Bool.false_eq_true, ite_false] at hZ
    rw [hB1, hA1, hsub1] at hZ
    simp only [Rat.cast_min, Rat.cast_max, Rat.cast_div, Rat.cast_sub, Rat.cast_one, mkRat_cast_real]
    push_cast
    have hlo : ((ChenCoarse.raw (i - 189)).fl : ℝ) / (ChenCoarse.precision : ℝ) /
          (((i : ℝ) + 1) / 189 - 1) -
        ((ChenCoarse.raw (i + 1)).Fu : ℝ) / (ChenCoarse.precision : ℝ) / ((i : ℝ) / 189) ≤
        normf (s - 1) - normF s := by
      simp only [Nat.cast_add, Nat.cast_one] at hY hZ
      linarith [hZ.1, hY.2]
    have hhi : normf (s - 1) - normF s ≤
        ((ChenCoarse.raw (i + 1 - 189)).fu : ℝ) / (ChenCoarse.precision : ℝ) /
          ((i : ℝ) / 189 - 1) -
        ((ChenCoarse.raw i).Fl : ℝ) / (ChenCoarse.precision : ℝ) / (((i : ℝ) + 1) / 189) := by
      simp only [Nat.cast_add, Nat.cast_one] at hY hZ
      linarith [hZ.2, hY.1]
    have hsB' : s < ((i : ℝ) + 1) / 189 := by push_cast at hsB; exact hsB
    exact ⟨div_interval_lower hA hsA hsB' hlo, div_interval_upper hA hsA hsB' hhi⟩

theorem drange_sound_f {i : ℕ} (hi1 : 378 ≤ i) (hi2 : i < 1512)
    {s : ℝ} (hsA : (i : ℝ) / 189 < s) (hsB : s < ((i + 1 : ℕ) : ℝ) / 189) :
    ((ChenCoarse.drange false i 2).1 : ℝ) ≤ normf' s ∧
    normf' s ≤ ((ChenCoarse.drange false i 2).2 : ℝ) := by
  have hA : 0 < (i : ℝ) / 189 := by
    have : (378 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    linarith
  have hs2 : 2 < s := by
    have : (378 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    linarith
  have hY := norm_cell_bounds (isF := false) (by omega) hi2 hsA hsB
  simp only [Bool.false_eq_true, ite_false] at hY
  unfold ChenCoarse.drange
  simp only [Bool.false_eq_true, ite_false]
  have hnotB2 : ¬ mkRat ((i + 1 : ℕ) : ℤ) 189 ≤ ((2 : ℕ) : ℚ) := by
    rw [Rat.mkRat_eq_div]
    have hq : (378 : ℚ) < ((i + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 378 < i + 1)
    push_cast at hq ⊢
    linarith
  simp only [hnotB2, ite_false]
  have hnot2 : ¬ s ≤ 2 := not_le.mpr hs2
  simp only [normf', hnot2, ite_false]
  have hsub1 : (i - 189 : ℕ) + 1 = i + 1 - 189 := by omega
  have hA1 : ((i - 189 : ℕ) : ℝ) / 189 = (i : ℝ) / 189 - 1 := by
    have hR : ((i - 189 : ℕ) : ℝ) + 189 = (i : ℝ) := by exact_mod_cast (by omega : i - 189 + 189 = i)
    linarith
  have hB1 : (((i - 189 : ℕ) + 1 : ℕ) : ℝ) / 189 = ((i + 1 : ℕ) : ℝ) / 189 - 1 := by
    push_cast; linarith
  have hZ := norm_cell_bounds (isF := true) (i := i - 189) (by omega) (by omega)
    (s := s - 1) (by rw [hA1]; linarith) (by rw [hB1]; linarith)
  simp only [ite_true] at hZ
  rw [hB1, hA1, hsub1] at hZ
  simp only [Rat.cast_min, Rat.cast_max, Rat.cast_div, Rat.cast_sub, Rat.cast_one, mkRat_cast_real]
  push_cast
  have hlo : ((ChenCoarse.raw (i - 189)).Fl : ℝ) / (ChenCoarse.precision : ℝ) /
        (((i : ℝ) + 1) / 189 - 1) -
      ((ChenCoarse.raw (i + 1)).fu : ℝ) / (ChenCoarse.precision : ℝ) / ((i : ℝ) / 189) ≤
      normF (s - 1) - normf s := by
    simp only [Nat.cast_add, Nat.cast_one] at hY hZ
    linarith [hZ.1, hY.2]
  have hhi : normF (s - 1) - normf s ≤
      ((ChenCoarse.raw (i + 1 - 189)).Fu : ℝ) / (ChenCoarse.precision : ℝ) /
        ((i : ℝ) / 189 - 1) -
      ((ChenCoarse.raw i).fl : ℝ) / (ChenCoarse.precision : ℝ) / (((i : ℝ) + 1) / 189) := by
    simp only [Nat.cast_add, Nat.cast_one] at hY hZ
    linarith [hZ.2, hY.1]
  have hsB' : s < ((i : ℝ) + 1) / 189 := by push_cast at hsB; exact hsB
  exact ⟨div_interval_lower hA hsA hsB' hlo, div_interval_upper hA hsA hsB' hhi⟩

private lemma normf''_le_guard_cell {i : ℕ} (hi1 : 378 ≤ i) (hi2 : i < 1512)
    {s : ℝ} (hsA : (i : ℝ) / 189 < s) (hsB : s < ((i + 1 : ℕ) : ℝ) / 189) :
    normf'' s ≤ 1 / 40000 := by
  have hok := ChenCoarse.allCurvOK i hi1 hi2
  unfold ChenCoarse.curvCellOK at hok
  dsimp only at hok
  have hprop := of_decide_eq_true hok
  have hmax_q := hprop.1
  have hmax_r : ((max (((ChenCoarse.drange true (i - 189) 3).2 -
        2 * (ChenCoarse.drange false i 2).1) / mkRat (i : ℤ) 189)
      (((ChenCoarse.drange true (i - 189) 3).2 -
        2 * (ChenCoarse.drange false i 2).1) / mkRat ((i + 1 : ℕ) : ℤ) 189) : ℚ) : ℝ) <
      ((1 : ℚ) / 40000 : ℚ) := by exact_mod_cast hmax_q
  simp only [Rat.cast_max, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one,
      mkRat_cast_real] at hmax_r
  push_cast at hmax_r
  have hfp := drange_sound_f hi1 hi2 hsA hsB
  have hA1 : ((i - 189 : ℕ) : ℝ) / 189 = (i : ℝ) / 189 - 1 := by
    have hR : ((i - 189 : ℕ) : ℝ) + 189 = (i : ℝ) := by exact_mod_cast (by omega : i - 189 + 189 = i)
    linarith
  have hB1 : (((i - 189 : ℕ) + 1 : ℕ) : ℝ) / 189 = ((i + 1 : ℕ) : ℝ) / 189 - 1 := by
    push_cast; linarith
  have hprevFp := drange_sound_F (i := i - 189) (by omega) (by omega)
    (s := s - 1) (by rw [hA1]; linarith) (by rw [hB1]; linarith)
  have hs2 : 2 < s := by
    have : (378 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    linarith
  have hnot2 : ¬ s ≤ 2 := not_le.mpr hs2
  simp only [normf'', hnot2, ite_false]
  have hA : 0 < (i : ℝ) / 189 := by
    have : (378 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    linarith
  have hsB' : s < ((i : ℝ) + 1) / 189 := by push_cast at hsB; exact hsB
  have hnum : normF' (s - 1) - 2 * normf' s ≤
      ((ChenCoarse.drange true (i - 189) 3).2 : ℝ) - 2 * ((ChenCoarse.drange false i 2).1 : ℝ) := by
    linarith [hprevFp.2, hfp.1]
  have hup := div_interval_upper hA hsA hsB' hnum
  linarith

private lemma normF''_ge_guard_cell {i : ℕ} (hi1 : 567 ≤ i) (hi2 : i < 1512)
    {s : ℝ} (hsA : (i : ℝ) / 189 < s) (hsB : s < ((i + 1 : ℕ) : ℝ) / 189) :
    -(1 / 40000 : ℝ) ≤ normF'' s := by
  have hok := ChenCoarse.allCurvOK i (by omega) hi2
  unfold ChenCoarse.curvCellOK at hok
  dsimp only at hok
  have hnotB3 : ¬ mkRat ((i + 1 : ℕ) : ℤ) 189 ≤ 3 := by
    rw [Rat.mkRat_eq_div]
    have hq : (567 : ℚ) < ((i + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 567 < i + 1)
    push_cast at hq ⊢
    linarith
  simp only [hnotB3, ite_false] at hok
  have hprop := of_decide_eq_true hok
  have hmin_q := hprop.2
  have hmin_r : (-((1 : ℚ) / 40000) : ℚ) <
      ((min (((ChenCoarse.drange false (i - 189) 2).1 -
        2 * (ChenCoarse.drange true i 3).2) / mkRat (i : ℤ) 189)
      (((ChenCoarse.drange false (i - 189) 2).1 -
        2 * (ChenCoarse.drange true i 3).2) / mkRat ((i + 1 : ℕ) : ℤ) 189) : ℚ) : ℝ) := by
    exact_mod_cast hmin_q
  simp only [Rat.cast_min, Rat.cast_neg, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_one, mkRat_cast_real] at hmin_r
  push_cast at hmin_r
  have hFp := drange_sound_F (by omega) hi2 hsA hsB
  have hA1 : ((i - 189 : ℕ) : ℝ) / 189 = (i : ℝ) / 189 - 1 := by
    have hR : ((i - 189 : ℕ) : ℝ) + 189 = (i : ℝ) := by exact_mod_cast (by omega : i - 189 + 189 = i)
    linarith
  have hB1 : (((i - 189 : ℕ) + 1 : ℕ) : ℝ) / 189 = ((i + 1 : ℕ) : ℝ) / 189 - 1 := by
    push_cast; linarith
  have hprevfp := drange_sound_f (i := i - 189) (by omega) (by omega)
    (s := s - 1) (by rw [hA1]; linarith) (by rw [hB1]; linarith)
  have hs3 : 3 < s := by
    have : (567 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    linarith
  have hnot3 : ¬ s ≤ 3 := not_le.mpr hs3
  simp only [normF'', hnot3, ite_false]
  have hA : 0 < (i : ℝ) / 189 := by
    have : (567 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    linarith
  have hsB' : s < ((i : ℝ) + 1) / 189 := by push_cast at hsB; exact hsB
  have hnum : ((ChenCoarse.drange false (i - 189) 2).1 : ℝ) -
      2 * ((ChenCoarse.drange true i 3).2 : ℝ) ≤ normf' (s - 1) - 2 * normF' s := by
    linarith [hprevfp.1, hFp.2]
  have hlo := div_interval_lower hA hsA hsB' hnum
  linarith

theorem normf''_le_guard {s : ℝ} (hs2 : 2 < s) (hs8 : s < 8) :
    normf'' s ≤ 1 / 40000 := by
  set i : ℕ := Nat.floor (189 * s)
  have h189s_pos : 0 ≤ 189 * s := by linarith
  have hi_le : (i : ℝ) ≤ 189 * s := Nat.floor_le h189s_pos
  have hi_lt : 189 * s < (i : ℝ) + 1 := Nat.lt_floor_add_one (189 * s)
  have hi_ge378 : 378 ≤ i := Nat.le_floor (by norm_num; linarith)
  have hi_lt1512 : i < 1512 := by
    have : (i : ℝ) < 1512 := by linarith
    exact_mod_cast this
  rcases eq_or_lt_of_le hi_le with heq | hlt
  · have hi_gt378 : 378 < i := by
      have : (378 : ℝ) < (i : ℝ) := by linarith
      exact_mod_cast this
    have hs_eq : s = (i : ℝ) / 189 := by linarith
    have hca : ContinuousAt normf'' s := continuousOn_normf''.continuousAt (Ioi_mem_nhds hs2)
    have htend : Tendsto normf'' (𝓝[<] s) (𝓝 (normf'' s)) :=
      hca.tendsto.mono_left nhdsWithin_le_nhds
    have hleft : ((i - 1 : ℕ) : ℝ) / 189 < s := by
      rw [hs_eq]
      have : ((i - 1 : ℕ) : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : i - 1 < i)
      linarith
    have hev : ∀ᶠ x in 𝓝[<] s, normf'' x ≤ 1 / 40000 := by
      filter_upwards [Ioo_mem_nhdsLT hleft] with x hx
      have hsucc : ((i - 1 : ℕ) + 1 : ℕ) = i := by omega
      exact normf''_le_guard_cell (i := i - 1) (by omega) (by omega) hx.1 (by rw [hsucc, ← hs_eq]; exact hx.2)
    exact le_of_tendsto htend hev
  · exact normf''_le_guard_cell hi_ge378 hi_lt1512 (by linarith) (by push_cast; linarith)

theorem normF''_ge_guard {s : ℝ} (hs3 : 3 < s) (hs8 : s < 8) :
    -(1 / 40000 : ℝ) ≤ normF'' s := by
  set i : ℕ := Nat.floor (189 * s)
  have h189s_pos : 0 ≤ 189 * s := by linarith
  have hi_le : (i : ℝ) ≤ 189 * s := Nat.floor_le h189s_pos
  have hi_lt : 189 * s < (i : ℝ) + 1 := Nat.lt_floor_add_one (189 * s)
  have hi_ge567 : 567 ≤ i := Nat.le_floor (by norm_num; linarith)
  have hi_lt1512 : i < 1512 := by
    have : (i : ℝ) < 1512 := by linarith
    exact_mod_cast this
  rcases eq_or_lt_of_le hi_le with heq | hlt
  · have hi_gt567 : 567 < i := by
      have : (567 : ℝ) < (i : ℝ) := by linarith
      exact_mod_cast this
    have hs_eq : s = (i : ℝ) / 189 := by linarith
    have hca : ContinuousAt normF'' s := continuousOn_normF''.continuousAt (Ioi_mem_nhds hs3)
    have htend : Tendsto normF'' (𝓝[<] s) (𝓝 (normF'' s)) :=
      hca.tendsto.mono_left nhdsWithin_le_nhds
    have hleft : ((i - 1 : ℕ) : ℝ) / 189 < s := by
      rw [hs_eq]
      have : ((i - 1 : ℕ) : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : i - 1 < i)
      linarith
    have hev : ∀ᶠ x in 𝓝[<] s, -(1 / 40000 : ℝ) ≤ normF'' x := by
      filter_upwards [Ioo_mem_nhdsLT hleft] with x hx
      have hsucc : ((i - 1 : ℕ) + 1 : ℕ) = i := by omega
      exact normF''_ge_guard_cell (i := i - 1) (by omega) (by omega) hx.1 (by rw [hsucc, ← hs_eq]; exact hx.2)
    exact ge_of_tendsto htend hev
  · exact normF''_ge_guard_cell hi_ge567 hi_lt1512 (by linarith) (by push_cast; linarith)

/-! ### 5. One-sided coarse chord bounds on `[k / b, (k + 1) / b]` -/

theorem normf_coarse_chord_lower {b k : ℕ} (hb : 21 ≤ b) (_hk1 : 1 ≤ k) (hk8 : k + 1 ≤ 8 * b)
    {s : ℝ} (hs1 : (k : ℝ) / (b : ℝ) ≤ s) (hs2 : s ≤ ((k + 1 : ℕ) : ℝ) / (b : ℝ)) :
    chord normf ((k : ℝ) / (b : ℝ)) (((k + 1 : ℕ) : ℝ) / (b : ℝ)) s -
      1 / (40000 * 8 * 21 ^ 2 : ℝ) ≤ normf s := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb21 : (21 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  set a : ℝ := (k : ℝ) / (b : ℝ)
  set c : ℝ := ((k + 1 : ℕ) : ℝ) / (b : ℝ)
  have hac : a < c := by
    dsimp [a, c]; push_cast
    exact div_lt_div_of_pos_right (by linarith) hb_pos
  have hca : c - a = 1 / (b : ℝ) := by
    dsimp [a, c]; push_cast; field_simp [hb_pos.ne']; ring
  by_cases hk2b : k + 1 ≤ 2 * b
  · have hc2 : c ≤ 2 := by
      dsimp [c]
      rw [div_le_iff₀ hb_pos]
      have hR : ((k + 1 : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hk2b
      linarith
    have ha2 : a ≤ 2 := hac.le.trans hc2
    have hs_le2 : s ≤ 2 := hs2.trans hc2
    rw [normf_le_two hs_le2]
    unfold chord
    rw [normf_le_two ha2, normf_le_two hc2]
    norm_num
  · have h2bk : 2 * b ≤ k := by omega
    have ha2 : 2 ≤ a := by
      dsimp [a]
      rw [le_div_iff₀ hb_pos]
      have hR : 2 * (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2bk
      linarith
    have hc8 : c ≤ 8 := by
      dsimp [c]
      rw [div_le_iff₀ hb_pos]
      have hR : ((k + 1 : ℕ) : ℝ) ≤ 8 * (b : ℝ) := by exact_mod_cast hk8
      linarith
    have hcont : ContinuousOn normf (Set.Icc a c) :=
      normf_continuousOn.mono fun x hx => show 0 < x by linarith [hx.1]
    have hd1 : ∀ x ∈ Set.Ioo a c, HasDerivAt normf (normf' x) x := fun x hx =>
      hasDerivAt_normf_of_gt_two (by linarith [hx.1])
    have hd2 : ∀ x ∈ Set.Ioo a c, HasDerivAt normf' (normf'' x) x := fun x hx =>
      hasDerivAt_normf'_of_gt_two (by linarith [hx.1])
    have hM : ∀ x ∈ Set.Ioo a c, normf'' x ≤ 1 / 40000 := fun x hx =>
      normf''_le_guard (by linarith [hx.1]) (by linarith [hx.2])
    have hlo := chord_lower_of_secondDeriv_le hac hcont hd1 hd2 hM s ⟨hs1, hs2⟩
    have hq : (s - a) * (c - s) ≤ (1 / (b : ℝ)) ^ 2 / 4 := by
      rw [← hca]; exact mul_sub_le_sq_div_four
    have hsq : (1 / (b : ℝ)) ^ 2 ≤ (1 / 21 : ℝ) ^ 2 := by
      have h1 : 1 / (b : ℝ) ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num) hb21
      exact pow_le_pow_left₀ (by positivity) h1 2
    have herr : (1 / 40000 / 2 : ℝ) * (s - a) * (c - s) ≤ 1 / (40000 * 8 * 21 ^ 2 : ℝ) := by
      have h1 : (s - a) * (c - s) ≤ (1 / 21 : ℝ) ^ 2 / 4 := by linarith
      nlinarith
    linarith

theorem normF_coarse_chord_upper {b k : ℕ} (hb : 21 ≤ b) (hk1 : 1 ≤ k) (hk8 : k + 1 ≤ 8 * b)
    {s : ℝ} (hs1 : (k : ℝ) / (b : ℝ) ≤ s) (hs2 : s ≤ ((k + 1 : ℕ) : ℝ) / (b : ℝ)) :
    normF s ≤ chord normF ((k : ℝ) / (b : ℝ)) (((k + 1 : ℕ) : ℝ) / (b : ℝ)) s +
      1 / (40000 * 8 * 21 ^ 2 : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb21 : (21 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  set a : ℝ := (k : ℝ) / (b : ℝ)
  set c : ℝ := ((k + 1 : ℕ) : ℝ) / (b : ℝ)
  have ha0 : 0 < a := by
    dsimp [a]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact div_pos (by linarith) hb_pos
  have hac : a < c := by
    dsimp [a, c]; push_cast
    exact div_lt_div_of_pos_right (by linarith) hb_pos
  have hca : c - a = 1 / (b : ℝ) := by
    dsimp [a, c]; push_cast; field_simp [hb_pos.ne']; ring
  have hc8 : c ≤ 8 := by
    dsimp [c]
    rw [div_le_iff₀ hb_pos]
    have hR : ((k + 1 : ℕ) : ℝ) ≤ 8 * (b : ℝ) := by exact_mod_cast hk8
    linarith
  have hcont : ContinuousOn normF (Set.Icc a c) :=
    normF_continuousOn.mono fun x hx => show 0 < x by linarith [hx.1]
  have hd1 : ∀ x ∈ Set.Ioo a c, HasDerivAt normF (normF' x) x := fun x hx =>
    hasDerivAt_normF (by linarith [hx.1])
  have h_case : (∀ x ∈ Set.Ioo a c, HasDerivAt normF' (normF'' x) x) ∧
      (∀ x ∈ Set.Ioo a c, -(1 / 40000 : ℝ) ≤ normF'' x) := by
    by_cases hk3b : k + 1 ≤ 3 * b
    · have hc3 : c ≤ 3 := by
        dsimp [c]
        rw [div_le_iff₀ hb_pos]
        have hR : ((k + 1 : ℕ) : ℝ) ≤ 3 * (b : ℝ) := by exact_mod_cast hk3b
        linarith
      refine ⟨fun x hx => hasDerivAt_normF'_of_lt_three (by linarith [hx.1]) (by linarith [hx.2]),
        fun x hx => ?_⟩
      have hx3 : x ≤ 3 := by linarith [hx.2]
      simp only [normF'', hx3, ite_true]
      have hpos : (0 : ℝ) < 2 / x ^ 3 := by
        have hx0 : 0 < x := by linarith [hx.1]
        positivity
      linarith
    · have h3bk : 3 * b ≤ k := by omega
      have ha3 : 3 ≤ a := by
        dsimp [a]
        rw [le_div_iff₀ hb_pos]
        have hR : 3 * (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast h3bk
        linarith
      exact ⟨fun x hx => hasDerivAt_normF'_of_gt_three (by linarith [hx.1]),
        fun x hx => normF''_ge_guard (by linarith [hx.1]) (by linarith [hx.2])⟩
  have hup := chord_upper_of_secondDeriv_ge hac hcont hd1 h_case.1 h_case.2 s ⟨hs1, hs2⟩
  have hq : (s - a) * (c - s) ≤ (1 / (b : ℝ)) ^ 2 / 4 := by
    rw [← hca]; exact mul_sub_le_sq_div_four
  have hsq : (1 / (b : ℝ)) ^ 2 ≤ (1 / 21 : ℝ) ^ 2 := by
    have h1 : 1 / (b : ℝ) ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num) hb21
    exact pow_le_pow_left₀ (by positivity) h1 2
  have herr : (1 / 40000 / 2 : ℝ) * (s - a) * (c - s) ≤ 1 / (40000 * 8 * 21 ^ 2 : ℝ) := by
    have h1 : (s - a) * (c - s) ≤ (1 / 21 : ℝ) ^ 2 / 4 := by linarith
    nlinarith
  linarith

end CoarseAnalyticAux
