import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.LinearSieveBJS.Theorem6
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.LinearSieveInduction.MertensCond
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.External.BuchstabSeries.AdjointEvaluation
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core

namespace BjsBridge

open BuchstabSwitching
open MeasureTheory intervalIntegral
open scoped BigOperators

/-! ### 1. Discharged BJS Explicit Linear Sieve Bounds -/

/-- All-level upper sieve with the Buchstab-series premise discharged. -/
theorem upper_explicit {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D ε : ℝ}
    (hz : 1 < z) (hDz : z ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hprime : ∀ p ∈ Q ∪ P', p.Prime)
    (hQ_V : 0 ≤ eulerProd g Q)
    (hP'_lt : ∀ p ∈ P', (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε)) :
    let s := Real.log D / Real.log z
    sieveCount I a (Q ∪ P') ≤
      (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
          sieveMass I a * eulerProd g (Q ∪ P') + riRemPlus I a (gProd g) Q P' D := by
  have hs : 1 ≤ Real.log D / Real.log z :=
    (le_div_iff₀ (Real.log_pos hz)).2 (by simpa using Real.log_le_log (by linarith : 0 < z) hDz)
  exact bjs_linear_sieve_upper hdisj a g hz hDz hε0 hε validDecaySeq_const ha hprime hQ_V
    hP'_lt hg hCond (BuchstabSwitching.External.buchstabSeriesPremise_proved.1 _ hs)

/-- All-level lower sieve with the Buchstab-series premise discharged. -/
theorem lower_explicit {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D ε : ℝ}
    (hz : 1 < z) (hDz : z ^ 2 ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hprime : ∀ p ∈ Q ∪ P', p.Prime)
    (hQ_V : 0 ≤ eulerProd g Q)
    (hP'_lt : ∀ p ∈ P', (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε)) :
    let s := Real.log D / Real.log z
    (buchstabf cBuchstab s - ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
          sieveMass I a * eulerProd g (Q ∪ P') - riRemMinus I a (gProd g) Q P' D ≤
      sieveCount I a (Q ∪ P') := by
  have hs : 2 ≤ Real.log D / Real.log z := by
    apply (le_div_iff₀ (Real.log_pos hz)).2
    have h := Real.log_le_log (by positivity : 0 < z ^ 2) hDz
    simpa [Real.log_pow] using h
  exact bjs_linear_sieve_lower hdisj a g hz hDz hε0 hε validDecaySeq_const ha hprime hQ_V
    hP'_lt hg hCond (BuchstabSwitching.External.buchstabSeriesPremise_proved.2 _ hs)

/-! ### 2. Lifting `AllLevelsMertensCondFrom` to `AllLevelsMertensCond` -/

/-- If all primes in `P'` satisfy `u ≤ p`, then `AllLevelsMertensCondFrom g P' u K`
upgrades directly to unconditional `AllLevelsMertensCond g P' K`. -/
theorem allLevelsMertensCond_of_from_and_ge {g : ℕ → ℝ} {P' : Finset ℕ} {u K : ℝ}
    (hg : ∀ p ∈ P', g p ≤ 1)
    (hP'_ge : ∀ p ∈ P', u ≤ (p : ℝ))
    (hK : 1 ≤ K)
    (hCond : AllLevelsMertensCondFrom g P' u K) :
    AllLevelsMertensCond g P' K := by
  intro w z₁ hw hwz
  rcases le_or_gt u w with huw | hwu
  · exact hCond hw huw hwz
  · have hemp_w : P'.filter (fun p : ℕ => (p : ℝ) < w) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hp hpw
      linarith [hP'_ge p hp]
    rw [hemp_w, sieveV, Finset.prod_empty]
    rcases le_or_gt z₁ u with hzu | huz
    · have hemp_z : P'.filter (fun p : ℕ => (p : ℝ) < z₁) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hp hpz
        linarith [hP'_ge p hp]
      rw [hemp_z, sieveV, Finset.prod_empty, mul_one]
      have hlogw : 0 < Real.log w := Real.log_pos hw
      have hlog_le : Real.log w ≤ Real.log z₁ := Real.log_le_log (by linarith) hwz
      have hratio : 1 ≤ Real.log z₁ / Real.log w := (one_le_div hlogw).mpr hlog_le
      nlinarith
    · have hu1 : 1 < u := lt_trans hw hwu
      have hfrom := hCond hu1 le_rfl huz.le
      have hemp_u : P'.filter (fun p : ℕ => (p : ℝ) < u) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hp hpu
        linarith [hP'_ge p hp]
      rw [hemp_u, sieveV, Finset.prod_empty] at hfrom
      have hlogw : 0 < Real.log w := Real.log_pos hw
      have hlogz : 0 < Real.log z₁ := Real.log_pos (lt_trans hu1 huz)
      have hlog_wu : Real.log w ≤ Real.log u := Real.log_le_log (by linarith) hwu.le
      have hdiv : Real.log z₁ / Real.log u ≤ Real.log z₁ / Real.log w :=
        div_le_div_of_nonneg_left hlogz.le hlogw hlog_wu
      have hV_nn : 0 ≤ sieveV g (P'.filter (fun p : ℕ => (p : ℝ) < z₁)) :=
        sieveV_nonneg fun p hp => hg p (Finset.filter_subset _ P' hp)
      have hK_nn : 0 ≤ K := by linarith
      exact hfrom.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hK_nn) hV_nn)

/-! ### 3. Normalized Buchstab Functions `u_F`, `u_f` and Scaling Identities -/

/-- Normalized upper Buchstab function `u_F(s) = s * F(2, s) / 2`. -/
noncomputable def u_F (s : ℝ) : ℝ := s * buchstabF 2 s / 2

/-- Normalized lower Buchstab function `u_f(s) = s * f(2, s) / 2`. -/
noncomputable def u_f (s : ℝ) : ℝ := s * buchstabf 2 s / 2

theorem buchstabF_cBuchstab_eq (s : ℝ) :
    buchstabF cBuchstab s = Real.exp Real.eulerMascheroniConstant * buchstabF 2 s := by
  rw [buchstabF_smul cBuchstab s, buchstabF_smul 2 s, cBuchstab]
  ring

theorem buchstabf_cBuchstab_eq (s : ℝ) :
    buchstabf cBuchstab s = Real.exp Real.eulerMascheroniConstant * buchstabf 2 s := by
  rw [buchstabf_smul cBuchstab s, buchstabf_smul 2 s, cBuchstab]
  ring

theorem buchstabF_two_eq {s : ℝ} (hs : s ≠ 0) :
    buchstabF 2 s = 2 * u_F s / s := by
  unfold u_F
  field_simp

theorem buchstabf_two_eq {s : ℝ} (hs : s ≠ 0) :
    buchstabf 2 s = 2 * u_f s / s := by
  unfold u_f
  field_simp

theorem buchstabF_cBuchstab_mul_exp_neg_gamma {s : ℝ} (hs : s ≠ 0) :
    buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) = 2 * u_F s / s := by
  rw [buchstabF_cBuchstab_eq, buchstabF_two_eq hs]
  have h1 : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp Real.eulerMascheroniConstant * (2 * u_F s / s) * Real.exp (-Real.eulerMascheroniConstant)
      = (Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant)) * (2 * u_F s / s) := by
        ring
    _ = 2 * u_F s / s := by rw [h1, one_mul]

theorem buchstabf_cBuchstab_mul_exp_neg_gamma {s : ℝ} (hs : s ≠ 0) :
    buchstabf cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) = 2 * u_f s / s := by
  rw [buchstabf_cBuchstab_eq, buchstabf_two_eq hs]
  have h1 : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp Real.eulerMascheroniConstant * (2 * u_f s / s) * Real.exp (-Real.eulerMascheroniConstant)
      = (Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant)) * (2 * u_f s / s) := by
        ring
    _ = 2 * u_f s / s := by rw [h1, one_mul]

theorem u_F_on_zero_three {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : u_F s = 1 := by
  unfold u_F
  rw [buchstabF_on_zero_three 2 hs0 hs3]
  have hne : s ≠ 0 := hs0.ne'
  field_simp

theorem u_f_le_two {s : ℝ} (hs : s ≤ 2) : u_f s = 0 := by
  unfold u_f
  rw [buchstabf_le_two 2 hs]
  ring

theorem u_F_integral_eq {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    u_F s - u_F a = ∫ t in a..s, u_f (t - 1) / (t - 1) := by
  have h := buchstabF_integral_eq 2 ha has
  have hcongr : ∫ t in a..s, buchstabf 2 (t - 1) = ∫ t in a..s, 2 * (u_f (t - 1) / (t - 1)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le has] at ht
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    rw [buchstabf_two_eq ht1]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul] at h
  unfold u_F
  linarith

theorem u_f_integral_eq {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    u_f s - u_f a = ∫ t in a..s, u_F (t - 1) / (t - 1) := by
  have h := buchstabf_integral_eq 2 ha has
  have hcongr : ∫ t in a..s, buchstabF 2 (t - 1) = ∫ t in a..s, 2 * (u_F (t - 1) / (t - 1)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le has] at ht
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    rw [buchstabF_two_eq ht1]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul] at h
  unfold u_f
  linarith

theorem u_F_continuousOn : ContinuousOn u_F (Set.Ioi 0) :=
  (continuousOn_id.mul (buchstabF_continuousOn 2)).div_const 2

theorem u_f_continuousOn : ContinuousOn u_f (Set.Ioi 0) :=
  (continuousOn_id.mul (buchstabf_continuousOn 2)).div_const 2

theorem u_f_nonneg (s : ℝ) : 0 ≤ u_f s := by
  by_cases hs : s ≤ 2
  · rw [u_f_le_two hs]
  · have hs2 : 2 < s := lt_of_not_ge hs
    have hmono := buchstabf_monotoneOn (c := 2) (by norm_num)
    have hf_nn : 0 ≤ buchstabf 2 s := by
      have h2 := hmono (by simp : (2 : ℝ) ∈ Set.Ioi 0) (by simp; linarith : s ∈ Set.Ioi 0) hs2.le
      rwa [buchstabf_le_two 2 le_rfl] at h2
    unfold u_f
    positivity

theorem u_F_ge_one {s : ℝ} (hs : 0 < s) : 1 ≤ u_F s := by
  by_cases hs3 : s ≤ 3
  · rw [u_F_on_zero_three hs hs3]
  · have h3s : 3 ≤ s := le_of_not_ge hs3
    have hI := u_F_integral_eq (a := 3) (by norm_num) h3s
    have hF3 : u_F 3 = 1 := u_F_on_zero_three (by norm_num) le_rfl
    have hint_nn : 0 ≤ ∫ t in (3 : ℝ)..s, u_f (t - 1) / (t - 1) := by
      refine intervalIntegral.integral_nonneg h3s fun t ht => ?_
      exact div_nonneg (u_f_nonneg _) (by linarith [ht.1])
    linarith

theorem u_F_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ u_F s :=
  le_trans zero_le_one (u_F_ge_one hs)

theorem u_F_monotoneOn : MonotoneOn u_F (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases le_or_gt b 3 with hb3 | hb3
  · rw [u_F_on_zero_three ha (hab.trans hb3), u_F_on_zero_three hb hb3]
  · rcases le_or_gt a 3 with ha3 | ha3
    · rw [u_F_on_zero_three ha ha3]
      exact u_F_ge_one hb
    · have hI := u_F_integral_eq (a := a) (by linarith) hab
      have hint_nn : 0 ≤ ∫ t in a..b, u_f (t - 1) / (t - 1) := by
        refine intervalIntegral.integral_nonneg hab fun t ht => ?_
        exact div_nonneg (u_f_nonneg _) (by linarith [ht.1])
      linarith

theorem u_f_monotoneOn : MonotoneOn u_f (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases le_or_gt b 2 with hb2 | hb2
  · rw [u_f_le_two (hab.trans hb2), u_f_le_two hb2]
  · rcases le_or_gt a 2 with ha2 | ha2
    · rw [u_f_le_two ha2]
      exact u_f_nonneg b
    · have hI := u_f_integral_eq (a := a) (by linarith) hab
      have hint_nn : 0 ≤ ∫ t in a..b, u_F (t - 1) / (t - 1) := by
        refine intervalIntegral.integral_nonneg hab fun t ht => ?_
        exact div_nonneg (u_F_nonneg (by linarith [ht.1])) (by linarith [ht.1])
      linarith

theorem u_F_le_self {s : ℝ} (hs : 1 ≤ s) : u_F s ≤ s := by
  have hanti := buchstabF_antitoneOn (c := 2) (by norm_num)
  have hle : buchstabF 2 s ≤ buchstabF 2 1 :=
    hanti (by simp : (1 : ℝ) ∈ Set.Ioi 0) (by simp; linarith : s ∈ Set.Ioi 0) hs
  have hF1 : buchstabF 2 1 = 2 := by
    rw [buchstabF_on_zero_two 2 (by norm_num) (by norm_num)]
    norm_num
  rw [hF1] at hle
  unfold u_F
  nlinarith

theorem u_f_le_self {s : ℝ} (hs : 1 ≤ s) : u_f s ≤ s := by
  have hlt := buchstabf_lt_buchstabF (c := 2) (by norm_num) (by linarith : 0 < s)
  have hle : u_f s ≤ u_F s := by
    unfold u_f u_F
    nlinarith
  exact hle.trans (u_F_le_self hs)

/-! ### 4. Exact Real Direct and Switched Integral Targets -/

/-- Direct sieve kernel `4 * u_{f/F}(rem / t_q) / rem`. -/
noncomputable def directKernel (q : ℕ) (isLower : Bool) (rem : ℝ) : ℝ :=
  4 * (if isLower then u_f (rem / ChenCore.cutR q) else u_F (rem / ChenCore.cutR q)) / rem

/-- Iterated direct integral over the marked bin intervals `[t_i, t_{i+1}]`. -/
noncomputable def directIterIntegral (q : ℕ) (isLower : Bool) : List ℕ → ℝ → ℝ
  | [], rem => directKernel q isLower rem
  | i :: rest, rem =>
      ∫ x in ChenCore.cutR i..ChenCore.cutR (i + 1),
        (1 / x) * directIterIntegral q isLower rest (rem - x)

/-- Weighted contribution of a single row `(ids, q, w)` in `ChenCore.weightTable`. -/
noncomputable def directRowIntegral (row : List ℕ × ℕ × ℤ) : ℝ :=
  let ids := row.1
  let q := row.2.1
  let w := row.2.2
  ((w : ℝ) / (1000 * (ChenCore.occFact ids : ℝ))) *
    directIterIntegral q (decide (0 < w)) ids ChenCore.θ

/-- Exact real direct sieve integral target `A`. -/
noncomputable def realDirectIntegral : ℝ :=
  (ChenCore.weightTable.map directRowIntegral).sum

/-- Iterated switching slice integral over `x_a ∈ [t_{v_a}, t_{v_a + 1}]` with `∑ x_a = rem`. -/
noncomputable def switchSliceIntegral : List ℕ → ℝ → ℝ
  | [], _ => 0
  | [i], rem =>
      if ChenCore.cutR i ≤ rem ∧ rem ≤ ChenCore.cutR (i + 1) then 1 / rem else 0
  | i :: rest, rem =>
      ∫ x in ChenCore.cutR i..ChenCore.cutR (i + 1),
        (1 / x) * switchSliceIntegral rest (rem - x)

/-- Normalized slice integral `J(v)` for a switching occupancy `v`. -/
noncomputable def switchOccJ (v : List ℕ) : ℝ :=
  switchSliceIntegral v 1 / (ChenCore.occFact v : ℝ)

/-- Exact real switching integral target `B = (4 / θ) * ∑_v max(W(v), 0) * J(v)`. -/
noncomputable def realSwitchIntegral : ℝ :=
  (4 / ChenCore.θ) *
    (ChenCore.allSwitchOccs.map (fun v => max (ChenCore.weightW v) 0 * switchOccJ v)).sum

theorem realSwitchIntegral_eq_sum_pos :
    realSwitchIntegral =
      (4 / ChenCore.θ) *
        ((ChenCore.allSwitchOccs.filter (fun v => decide (0 < ChenCore.weightMilli v))).map
          (fun v => ChenCore.weightW v * switchOccJ v)).sum := by
  unfold realSwitchIntegral
  apply congrArg ((4 / ChenCore.θ) * ·)
  have haux : ∀ l : List (List ℕ),
      (l.map (fun v => max (ChenCore.weightW v) 0 * switchOccJ v)).sum =
      ((l.filter (fun v => decide (0 < ChenCore.weightMilli v))).map
        (fun v => ChenCore.weightW v * switchOccJ v)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hpos : 0 < ChenCore.weightMilli v
      · have hWpos : 0 < ChenCore.weightW v := by
          unfold ChenCore.weightW
          have hR : (0 : ℝ) < (ChenCore.weightMilli v : ℝ) := by exact_mod_cast hpos
          positivity
        simp [hpos, max_eq_left hWpos.le, ih]
      · have hWle : ChenCore.weightW v ≤ 0 := by
          unfold ChenCore.weightW
          have hle : ChenCore.weightMilli v ≤ 0 := not_lt.mp hpos
          have hR : (ChenCore.weightMilli v : ℝ) ≤ 0 := by exact_mod_cast hle
          linarith
        simp [hpos, max_eq_right hWle, ih]
  exact haux ChenCore.allSwitchOccs

end BjsBridge
