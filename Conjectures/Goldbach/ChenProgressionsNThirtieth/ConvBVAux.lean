import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.TwinPrimes.UnconditionalShort

open Finset Filter
open scoped BigOperators Classical

namespace ConvBV

/-! ### 1. Definition and basic properties of `convAPError` -/

lemma coprime_mod_one_mem_filter {q : ℕ} (hq : q ≠ 0) :
    Nat.mod 1 q ∈ (Finset.range q).filter (fun c => Nat.Coprime c q) := by
  have hpos : 0 < q := Nat.pos_of_ne_zero hq
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt 1 hpos, ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with rfl | h1
  · simp
  · change (1 % q).Coprime q
    rw [Nat.mod_eq_of_lt h1]
    exact Nat.coprime_one_left q

/-- Maximal reduced-class arithmetic-progression error for the rectangular convolution
of primes in `I` with a real sequence `b` on `[1, K]`. -/
noncomputable def convAPError (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ) (q : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    ((Finset.range q).filter (fun c => Nat.Coprime c q)).sup'
      ⟨Nat.mod 1 q, coprime_mod_one_mem_filter hq⟩
      (fun c =>
        |(∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.mod (m * n) q = c then b n else 0)
         - (1 / (q.totient : ℝ)) *
           (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.Coprime (m * n) q then b n else 0)|)

theorem convAPError_nonneg (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ) (q : ℕ) :
    0 ≤ convAPError I K b q := by
  unfold convAPError
  split_ifs with hq
  · exact le_rfl
  · exact (abs_nonneg _).trans
      (Finset.le_sup'
        (f := fun c =>
          |(∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
              if Nat.mod (m * n) q = c then b n else 0)
           - (1 / (q.totient : ℝ)) *
             (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
              if Nat.Coprime (m * n) q then b n else 0)|)
        (coprime_mod_one_mem_filter hq))

theorem abs_conv_sub_main_le_convAPError (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ)
    {q c : ℕ} (hc : c < q) (hcop : Nat.Coprime c q) :
    |(∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
        if Nat.mod (m * n) q = c then b n else 0)
     - (1 / (q.totient : ℝ)) *
       (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
        if Nat.Coprime (m * n) q then b n else 0)| ≤
      convAPError I K b q := by
  have hq : q ≠ 0 := by omega
  unfold convAPError
  rw [dite_eq_right hq]
  exact Finset.le_sup'
    (f := fun a =>
      |(∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.mod (m * n) q = a then b n else 0)
       - (1 / (q.totient : ℝ)) *
         (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.Coprime (m * n) q then b n else 0)|)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcop⟩)

/-! ### 2. Character orthogonality and primitive-conductor factorization -/

noncomputable def charSumA (I : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ I.filter Nat.Prime, χ (m : ZMod q)

noncomputable def charSumB (K : ℕ) (b : ℕ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 K, (b n : ℂ) * χ (n : ZMod q)

noncomputable def maskSumA (I : Finset ℕ) (t : ℕ) {r : ℕ}
    (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ m ∈ I.filter (fun m => m.Prime ∧ Nat.Coprime m t), ψ (m : ZMod r)

noncomputable def maskSumB (K : ℕ) (b : ℕ → ℝ) (t : ℕ) {r : ℕ}
    (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n t), (b n : ℂ) * ψ (n : ZMod r)

private lemma trivChar_apply_nat {q : ℕ} [NeZero q] (k : ℕ) :
    (1 : DirichletCharacter ℂ q) (k : ZMod q) = if Nat.Coprime k q then 1 else 0 := by
  by_cases hcop : Nat.Coprime k q
  · have hu : IsUnit (k : ZMod q) := (ZMod.isUnit_iff_coprime k q).mpr hcop
    rw [ite_eq_left hcop, MulChar.one_apply hu]
  · have hnu : ¬ IsUnit (k : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime k q).mp hu)
    rw [ite_eq_right hcop, MulChar.map_nonunit _ hnu]

private lemma conv_char_orthogonality (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ)
    {q c : ℕ} (hq : 1 ≤ q) (hc : c < q) (hcop : Nat.Coprime c q) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
      χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ) =
    (q.totient : ℂ) *
      (((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.mod (m * n) q = c then b n else 0)
        - (1 / (q.totient : ℝ)) *
          (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.Coprime (m * n) q then b n else 0) : ℝ) : ℂ) := by
  have hu : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have huinv : IsUnit (c : ZMod q)⁻¹ := by
    obtain ⟨u, hu'⟩ := hu
    rw [← hu', ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hmod_iff : ∀ k : ℕ, (c : ZMod q) = (k : ZMod q) ↔ Nat.mod k q = c := by
    intro k
    change (c : ZMod q) = (k : ZMod q) ↔ k % q = c
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc]
    exact eq_comm
  have hprod_expand : ∀ χ : DirichletCharacter ℂ q,
      charSumA I χ * charSumB K b χ =
        ∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          (b n : ℂ) * χ ((m * n : ℕ) : ZMod q) := by
    intro χ
    unfold charSumA charSumB
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_mul, map_mul]
    ring
  have hall :
      ∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ) =
      (q.totient : ℂ) *
        ((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.mod (m * n) q = c then b n else 0 : ℝ) : ℂ) := by
    simp_rw [hprod_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ m ∈ I.filter Nat.Prime,
        ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ Finset.Icc 1 K,
          χ (c : ZMod q)⁻¹ * ((b n : ℂ) * χ ((m * n : ℕ) : ZMod q)) =
        (q.totient : ℂ) *
          ((∑ n ∈ Finset.Icc 1 K, if Nat.mod (m * n) q = c then b n else 0 : ℝ) : ℂ) := by
      intro m _
      rw [Finset.sum_comm]
      have hinner : ∀ n ∈ Finset.Icc 1 K,
          ∑ χ : DirichletCharacter ℂ q,
            χ (c : ZMod q)⁻¹ * ((b n : ℂ) * χ ((m * n : ℕ) : ZMod q)) =
          (q.totient : ℂ) * ((if Nat.mod (m * n) q = c then b n else 0 : ℝ) : ℂ) := by
        intro n _
        have : NeZero q := ⟨by omega⟩
        have hrearr :
            ∑ χ : DirichletCharacter ℂ q,
              χ (c : ZMod q)⁻¹ * ((b n : ℂ) * χ ((m * n : ℕ) : ZMod q)) =
            (b n : ℂ) * ∑ χ : DirichletCharacter ℂ q,
              χ (c : ZMod q)⁻¹ * χ ((m * n : ℕ) : ZMod q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => by ring
        rw [hrearr]
        have horth_mn := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu ((m * n : ℕ) : ZMod q)
        have hsum_eq : (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * χ ((m * n : ℕ) : ZMod q)) =
            if (c : ZMod q) = ((m * n : ℕ) : ZMod q) then (q.totient : ℂ) else 0 := by
          convert horth_mn using 1
        rw [hsum_eq]
        by_cases h : (c : ZMod q) = ((m * n : ℕ) : ZMod q)
        · have h' := (hmod_iff (m * n)).mp h
          rw [ite_eq_left h, ite_eq_left h']
          ring
        · have h' : ¬ Nat.mod (m * n) q = c := fun hh => h ((hmod_iff (m * n)).mpr hh)
          rw [ite_eq_right h, ite_eq_right h']
          simp
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Complex.ofReal_sum]
    rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, Complex.ofReal_sum]
  have htriv :
      (1 : DirichletCharacter ℂ q) (c : ZMod q)⁻¹ *
        (charSumA I (1 : DirichletCharacter ℂ q) * charSumB K b (1 : DirichletCharacter ℂ q)) =
      ((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.Coprime (m * n) q then b n else 0 : ℝ) : ℂ) := by
    have : NeZero q := ⟨by omega⟩
    rw [MulChar.one_apply huinv, one_mul, hprod_expand]
    simp_rw [trivChar_apply_nat]
    push_cast
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hsplit :
      (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ)) =
      (1 : DirichletCharacter ℂ q) (c : ZMod q)⁻¹ *
        (charSumA I (1 : DirichletCharacter ℂ q) * charSumB K b (1 : DirichletCharacter ℂ q)) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ) := by
    have hfilt : (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1) =
        Finset.univ.erase (1 : DirichletCharacter ℂ q) := by
      ext χ; simp
    rw [hfilt]
    exact (Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q => χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ))
      (Finset.mem_univ 1)).symm
  have hphi_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hsub :
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ) =
      (q.totient : ℂ) *
        ((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.mod (m * n) q = c then b n else 0 : ℝ) : ℂ) -
      ((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.Coprime (m * n) q then b n else 0 : ℝ) : ℂ) := by
    linear_combination hall - htriv - hsplit
  rw [hsub]
  push_cast
  field_simp [hphi_ne]

private lemma convAPError_le_char_sum (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    convAPError I K b q ≤
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumA I χ‖ * ‖charSumB K b χ‖ := by
  have hq0 : q ≠ 0 := by omega
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold convAPError
  rw [dite_eq_right hq0]
  apply Finset.sup'_le
  intro c hc
  obtain ⟨hcr, hcop⟩ := Finset.mem_filter.mp hc
  have hclt : c < q := Finset.mem_range.mp hcr
  have horth := conv_char_orthogonality I K b hq hclt hcop
  have hrhs_div :
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumA I χ‖ * ‖charSumB K b χ‖ =
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumA I χ‖ * ‖charSumB K b χ‖) / (q.totient : ℝ) := by ring
  rw [hrhs_div, le_div_iff₀ hphi_pos, mul_comm _ (q.totient : ℝ)]
  calc (q.totient : ℝ) *
        |(∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.mod (m * n) q = c then b n else 0)
         - (1 / (q.totient : ℝ)) *
           (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.Coprime (m * n) q then b n else 0)|
      = ‖(q.totient : ℂ) *
          (((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
              if Nat.mod (m * n) q = c then b n else 0)
            - (1 / (q.totient : ℝ)) *
              (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
                if Nat.Coprime (m * n) q then b n else 0) : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ)‖ := congrArg norm horth.symm
    _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ)‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumA I χ‖ * ‖charSumB K b χ‖ := by
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [norm_mul, norm_mul]
        exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (χ.norm_le_one _)

private lemma char_apply_eq_primitive_mask {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ (n : ZMod q) =
      if Nat.Coprime n (q / χ.conductor) then
        χ.primitiveCharacter (n : ZMod χ.conductor)
      else 0 := by
  have hdvd : χ.conductor ∣ q := χ.conductor_dvd_level
  have hmul : χ.conductor * (q / χ.conductor) = q := Nat.mul_div_cancel' hdvd
  by_cases hqcop : Nat.Coprime n q
  · have htcop : Nat.Coprime n (q / χ.conductor) := by
      rw [← hmul] at hqcop
      exact (Nat.coprime_mul_iff_right.mp hqcop).2
    rw [ite_eq_left htcop]
    simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime hqcop.isCoprime).symm
  · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hqcop ((ZMod.isUnit_iff_coprime n q).mp hu)
    rw [MulChar.map_nonunit χ hnu]
    split_ifs with htcop
    · have hrcop : ¬ Nat.Coprime n χ.conductor := by
        intro hrc
        apply hqcop
        rw [← hmul]
        exact Nat.coprime_mul_iff_right.mpr ⟨hrc, htcop⟩
      have hnu' : ¬ IsUnit (n : ZMod χ.conductor) :=
        fun hu => hrcop ((ZMod.isUnit_iff_coprime n χ.conductor).mp hu)
      exact (MulChar.map_nonunit χ.primitiveCharacter hnu').symm
    · rfl

private lemma charSumA_eq_maskSumA (I : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charSumA I χ = maskSumA I (q / χ.conductor) χ.primitiveCharacter := by
  unfold charSumA maskSumA
  have hfilt : I.filter (fun m => m.Prime ∧ Nat.Coprime m (q / χ.conductor)) =
      (I.filter Nat.Prime).filter (fun m => Nat.Coprime m (q / χ.conductor)) := by
    ext m; simp only [Finset.mem_filter]; tauto
  rw [hfilt]
  symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => (char_apply_eq_primitive_mask χ m).symm

private lemma charSumB_eq_maskSumB (K : ℕ) (b : ℕ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charSumB K b χ = maskSumB K b (q / χ.conductor) χ.primitiveCharacter := by
  unfold charSumB maskSumB
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [char_apply_eq_primitive_mask χ n]
  split_ifs <;> simp

theorem convAPError_sum_le_primitive (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ) (j Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ j) * convAPError I K b q ≤
      ∑ t ∈ Finset.Icc 1 Q,
        (((t.divisors.card : ℝ) ^ j) / (t.totient : ℝ)) *
        ∑ r ∈ Finset.Icc 1 Q,
          (((r.divisors.card : ℝ) ^ j) / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            ‖maskSumA I t ψ‖ * ‖maskSumB K b t ψ‖ := by
  let dom := (Finset.Icc 1 Q).sigma fun q =>
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)
  let cod := ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).sigma fun tr =>
    (Finset.univ : Finset (DirichletCharacter ℂ tr.2)).filter
      (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)
  let e : (q : ℕ) × DirichletCharacter ℂ q → (tr : ℕ × ℕ) × DirichletCharacter ℂ tr.2 :=
    fun x => ⟨(x.1 / x.2.conductor, x.2.conductor), x.2.primitiveCharacter⟩
  have h1 :
      ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ j) * convAPError I K b q ≤
      ∑ x ∈ dom,
        (((x.1.divisors.card : ℝ) ^ j) / (x.1.totient : ℝ)) *
          (‖charSumA I x.2‖ * ‖charSumB K b x.2‖) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hbound := convAPError_le_char_sum I K b hq1
    calc ((q.divisors.card : ℝ) ^ j) * convAPError I K b q
        ≤ ((q.divisors.card : ℝ) ^ j) *
            ((1 / (q.totient : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
                ‖charSumA I χ‖ * ‖charSumB K b χ‖) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (((q.divisors.card : ℝ) ^ j) / (q.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
              ‖charSumA I χ‖ * ‖charSumB K b χ‖ := by ring
      _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            (((q.divisors.card : ℝ) ^ j) / (q.totient : ℝ)) *
              (‖charSumA I χ‖ * ‖charSumB K b χ‖) := Finset.mul_sum _ _ _
  have h2 :
      ∑ x ∈ dom,
        (((x.1.divisors.card : ℝ) ^ j) / (x.1.totient : ℝ)) *
          (‖charSumA I x.2‖ * ‖charSumB K b x.2‖) ≤
      ∑ x ∈ dom,
        ((((e x).1.1.divisors.card : ℝ) ^ j) / ((e x).1.1.totient : ℝ)) *
        ((((e x).1.2.divisors.card : ℝ) ^ j) / ((e x).1.2.totient : ℝ)) *
        (‖maskSumA I (e x).1.1 (e x).2‖ * ‖maskSumB K b (e x).1.1 (e x).2‖) := by
    refine Finset.sum_le_sum fun x hx => ?_
    rcases Finset.mem_sigma.mp hx with ⟨hq, _⟩
    have hq1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hq).1
    have hdvd : x.2.conductor ∣ x.1 := x.2.conductor_dvd_level
    have hr_pos : 0 < x.2.conductor := Nat.pos_of_dvd_of_pos hdvd hq1
    have ht_pos : 0 < x.1 / x.2.conductor := Nat.div_pos (Nat.le_of_dvd hq1 hdvd) hr_pos
    have hmul : (x.1 / x.2.conductor) * x.2.conductor = x.1 := Nat.div_mul_cancel hdvd
    have htau : (x.1.divisors.card : ℝ) ^ j ≤
        ((x.1 / x.2.conductor).divisors.card : ℝ) ^ j *
          ((x.2.conductor).divisors.card : ℝ) ^ j := by
      have h0 : x.1.divisors.card ≤
          (x.1 / x.2.conductor).divisors.card * (x.2.conductor).divisors.card := by
        simpa only [hmul] using ExceptionalModuli.divisors_card_mul_le (x.1 / x.2.conductor) x.2.conductor
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h0) j
    have htot : ((x.1 / x.2.conductor).totient : ℝ) * ((x.2.conductor).totient : ℝ) ≤
        (x.1.totient : ℝ) := by
      have h0 := ExceptionalModuli.totient_mul_ge (x.1 / x.2.conductor) x.2.conductor
      rw [hmul] at h0
      exact_mod_cast h0
    have htot_pos : 0 < ((x.1 / x.2.conductor).totient : ℝ) * ((x.2.conductor).totient : ℝ) :=
      mul_pos (by exact_mod_cast Nat.totient_pos.mpr ht_pos)
        (by exact_mod_cast Nat.totient_pos.mpr hr_pos)
    have hfrac : (((x.1.divisors.card : ℝ) ^ j) / (x.1.totient : ℝ)) ≤
        ((((x.1 / x.2.conductor).divisors.card : ℝ) ^ j) / ((x.1 / x.2.conductor).totient : ℝ)) *
        ((((x.2.conductor).divisors.card : ℝ) ^ j) / ((x.2.conductor).totient : ℝ)) := by
      rw [div_mul_div_comm]
      exact div_le_div₀ (by positivity) htau htot_pos htot
    rw [charSumA_eq_maskSumA I x.2, charSumB_eq_maskSumB K b x.2]
    exact mul_le_mul_of_nonneg_right hfrac (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have he_maps : ∀ x ∈ dom, e x ∈ cod := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hq, hχ⟩
    have hq1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hq).1
    have hqQ : x.1 ≤ Q := (Finset.mem_Icc.mp hq).2
    have hχne : x.2 ≠ 1 := (Finset.mem_filter.mp hχ).2
    have hdvd : x.2.conductor ∣ x.1 := x.2.conductor_dvd_level
    have hr_pos : 0 < x.2.conductor := Nat.pos_of_dvd_of_pos hdvd hq1
    have hr_le : x.2.conductor ≤ Q := (Nat.le_of_dvd hq1 hdvd).trans hqQ
    have ht_pos : 0 < x.1 / x.2.conductor := Nat.div_pos (Nat.le_of_dvd hq1 hdvd) hr_pos
    have ht_le : x.1 / x.2.conductor ≤ Q := (Nat.div_le_self _ _).trans hqQ
    have hprim_ne : x.2.primitiveCharacter ≠ 1 := by
      intro hEq
      exact hχne ((OAI.LargePrimeGaps.primitiveCharacter_eq_one_iff hq1 x.2).mp hEq)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩, Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.primitiveCharacter_isPrimitive, hprim_ne⟩⟩
  have he_inj : Set.InjOn e (dom : Set _) := by
    intro x hx y hy heq
    rcases Finset.mem_sigma.mp hx with ⟨hqx, _⟩
    rcases Finset.mem_sigma.mp hy with ⟨hqy, _⟩
    have htr : (e x).1 = (e y).1 := congrArg Sigma.fst heq
    have ht_eq : x.1 / x.2.conductor = y.1 / y.2.conductor := congrArg Prod.fst htr
    have hr_eq : x.2.conductor = y.2.conductor := congrArg Prod.snd htr
    have hq_eq : x.1 = y.1 := by
      rw [← Nat.div_mul_cancel x.2.conductor_dvd_level,
          ← Nat.div_mul_cancel y.2.conductor_dvd_level, ht_eq, hr_eq]
    cases x with
    | mk qx χx =>
      cases y with
      | mk qy χy =>
        dsimp only at hq_eq
        subst hq_eq
        let hlift : (tr : ℕ × ℕ) × DirichletCharacter ℂ tr.2 → DirichletCharacter ℂ qx :=
          fun z => if h : z.1.2 ∣ qx then DirichletCharacter.changeLevel h z.2 else 1
        have hlx : hlift (e ⟨qx, χx⟩) = χx := by
          dsimp [hlift, e]
          rw [dite_eq_left χx.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
        have hly : hlift (e ⟨qx, χy⟩) = χy := by
          dsimp [hlift, e]
          rw [dite_eq_left χy.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
        have hχ_eq : χx = χy := by
          rw [← hlx, ← hly, heq]
        subst hχ_eq
        rfl
  let F : ((tr : ℕ × ℕ) × DirichletCharacter ℂ tr.2) → ℝ := fun z =>
    (((z.1.1.divisors.card : ℝ) ^ j) / (z.1.1.totient : ℝ)) *
    (((z.1.2.divisors.card : ℝ) ^ j) / (z.1.2.totient : ℝ)) *
    (‖maskSumA I z.1.1 z.2‖ * ‖maskSumB K b z.1.1 z.2‖)
  have h3 : ∑ x ∈ dom, F (e x) ≤ ∑ z ∈ cod, F z := by
    rw [← Finset.sum_image he_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_maps)
      (fun z _ _ => by dsimp [F]; positivity)
  have h4 : ∑ z ∈ cod, F z =
      ∑ t ∈ Finset.Icc 1 Q,
        (((t.divisors.card : ℝ) ^ j) / (t.totient : ℝ)) *
        ∑ r ∈ Finset.Icc 1 Q,
          (((r.divisors.card : ℝ) ^ j) / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            ‖maskSumA I t ψ‖ * ‖maskSumB K b t ψ‖ := by
    dsimp only [cod, F]
    rw [Finset.sum_sigma, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => by ring
  exact (h1.trans h2).trans (h3.trans h4.le)

/-! ### 3. Small-conductor prime character sum estimates via `PrimeBV` -/

private lemma primeFactors_card_le_log {t : ℕ} (ht : 1 ≤ t) :
    (t.primeFactors.card : ℝ) ≤ Real.log (t : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hpowR : (2 : ℝ) ^ t.primeFactors.card ≤ (t : ℝ) := by
    calc (2 : ℝ) ^ t.primeFactors.card
        = ∏ _p ∈ t.primeFactors, (2 : ℝ) := by simp
      _ ≤ ∏ p ∈ t.primeFactors, (p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num)
            (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
      _ = ((∏ p ∈ t.primeFactors, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ (t : ℝ) := by exact_mod_cast Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ t.primeFactors.card) hpowR
  rwa [Real.log_pow] at hlog

private lemma coprime_mod_iff (p r : ℕ) : Nat.Coprime (Nat.mod p r) r ↔ Nat.Coprime p r := by
  change (p % r).Coprime r ↔ p.Coprime r
  simp only [Nat.Coprime]
  rw [Nat.gcd_comm p r, Nat.gcd_rec r p, Nat.gcd_comm]

private lemma norm_prime_sum_le_totient_mul_error (Y : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {ψ : DirichletCharacter ℂ r} (hψ : ψ ≠ 1) :
    ‖∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, ψ (p : ZMod r)‖ ≤
      (r.totient : ℝ) * ChenCore.primeAPError (Y : ℝ) r := by
  have : NeZero r := ⟨by omega⟩
  let R := (Finset.range r).filter (fun c => Nat.Coprime c r)
  have hsum_zero : ∑ c ∈ R, ψ (c : ZMod r) = 0 := by
    have h0 := OAI.LargePrimeGaps.char_sum_range_zero hψ
    rw [← h0]
    dsimp [R]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcop : Nat.Coprime c r
    · rw [ite_eq_left hcop]
    · have hnu : ¬ IsUnit (c : ZMod r) := fun hu => hcop ((ZMod.isUnit_iff_coprime c r).mp hu)
      rw [ite_eq_right hcop, MulChar.map_nonunit ψ hnu]
  have hgroup :
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, ψ (p : ZMod r) =
      ∑ c ∈ R, ψ (c : ZMod r) * (ChenCore.primeAPCount (Y : ℝ) r c : ℂ) := by
    have hfilt_cop :
        ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, ψ (p : ZMod r) =
        ∑ p ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ Nat.Coprime p r), ψ (p : ZMod r) := by
      have h1 : (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ Nat.Coprime p r) =
          ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => Nat.Coprime p r) := by
        ext p; simp only [Finset.mem_filter]; tauto
      rw [h1]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hcop : Nat.Coprime p r
      · rw [ite_eq_left hcop]
      · have hnu : ¬ IsUnit (p : ZMod r) := fun hu => hcop ((ZMod.isUnit_iff_coprime p r).mp hu)
        rw [ite_eq_right hcop, MulChar.map_nonunit ψ hnu]
    rw [hfilt_cop]
    have hmaps : ∀ p ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ Nat.Coprime p r),
        Nat.mod p r ∈ R := by
      intro p hp
      have hcop : Nat.Coprime p r := (Finset.mem_filter.mp hp).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hr),
        (coprime_mod_iff p r).mpr hcop⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcopc : Nat.Coprime c r := (Finset.mem_filter.mp hc).2
    have hclt : c < r := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hfib : ((Finset.Icc 1 Y).filter (fun p => p.Prime ∧ Nat.Coprime p r)).filter
        (fun p => Nat.mod p r = c) =
        (Finset.Icc 1 ⌊(Y : ℝ)⌋₊).filter (fun p => p.Prime ∧ Nat.mod p r = c) := by
      rw [Nat.floor_natCast]
      ext p
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨⟨hI, hp, _⟩, hmod⟩; exact ⟨hI, hp, hmod⟩
      · intro ⟨hI, hp, hmod⟩
        refine ⟨⟨hI, hp, ?_⟩, hmod⟩
        exact (coprime_mod_iff p r).mp (hmod.symm ▸ hcopc)
    have hconst : ∀ p ∈ ((Finset.Icc 1 Y).filter (fun p => p.Prime ∧ Nat.Coprime p r)).filter
        (fun p => Nat.mod p r = c), ψ (p : ZMod r) = ψ (c : ZMod r) := by
      intro p hp
      have hmod : Nat.mod p r = c := (Finset.mem_filter.mp hp).2
      have hz : (p : ZMod r) = (c : ZMod r) := by
        rw [ZMod.natCast_eq_natCast_iff']
        change p % r = c % r
        rw [Nat.mod_eq_of_lt hclt]
        exact hmod
      rw [hz]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib]
    unfold ChenCore.primeAPCount
    ring
  have hsub :
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, ψ (p : ZMod r) =
      ∑ c ∈ R, ψ (c : ZMod r) *
        (((ChenCore.primeAPCount (Y : ℝ) r c : ℝ) -
          ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) := by
    rw [hgroup]
    have hzero : ∑ c ∈ R, ψ (c : ZMod r) * ((ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) = 0 := by
      rw [← Finset.sum_mul, hsum_zero, zero_mul]
    calc ∑ c ∈ R, ψ (c : ZMod r) * (ChenCore.primeAPCount (Y : ℝ) r c : ℂ)
        = (∑ c ∈ R, ψ (c : ZMod r) * (ChenCore.primeAPCount (Y : ℝ) r c : ℂ)) -
          ∑ c ∈ R, ψ (c : ZMod r) * ((ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) := by
          rw [hzero, sub_zero]
      _ = ∑ c ∈ R, ψ (c : ZMod r) *
            (((ChenCore.primeAPCount (Y : ℝ) r c : ℝ) -
              ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => by push_cast; ring
  have hcardR : R.card = r.totient := by
    dsimp [R]
    rw [Nat.totient]
    congr 1
    ext c
    simp [Nat.coprime_comm]
  rw [hsub]
  calc ‖∑ c ∈ R, ψ (c : ZMod r) *
          (((ChenCore.primeAPCount (Y : ℝ) r c : ℝ) -
            ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ c ∈ R, ‖ψ (c : ZMod r) *
          (((ChenCore.primeAPCount (Y : ℝ) r c : ℝ) -
            ChenCore.li2 (Y : ℝ) / (r.totient : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ R, ChenCore.primeAPError (Y : ℝ) r := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖ψ (c : ZMod r)‖ *
            |(ChenCore.primeAPCount (Y : ℝ) r c : ℝ) - ChenCore.li2 (Y : ℝ) / (r.totient : ℝ)| ≤
            |(ChenCore.primeAPCount (Y : ℝ) r c : ℝ) - ChenCore.li2 (Y : ℝ) / (r.totient : ℝ)| :=
          mul_le_of_le_one_left (abs_nonneg _) (ψ.norm_le_one _)
        have h2 := PrimeBV.abs_primeAPCount_sub_li2_le_primeAPError (Y : ℝ)
          (Finset.mem_range.mp (Finset.mem_filter.mp hc).1) (Finset.mem_filter.mp hc).2
        exact h1.trans h2
    _ = (r.totient : ℝ) * ChenCore.primeAPError (Y : ℝ) r := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardR]

theorem norm_maskSumA_Ioc_le (M₁ M₂ : ℕ) {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    {ψ : DirichletCharacter ℂ r} (hψ : ψ ≠ 1) :
    ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ ≤
      (r.totient : ℝ) *
        (ChenCore.primeAPError (M₂ : ℝ) r +
          if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) +
      Real.log (t : ℝ) / Real.log 2 := by
  have hmask_diff :
      ‖maskSumA (Finset.Ioc M₁ M₂) t ψ -
        ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r)‖ ≤
      Real.log (t : ℝ) / Real.log 2 := by
    have hsplit :
        (∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r)) =
        maskSumA (Finset.Ioc M₁ M₂) t ψ +
        ∑ p ∈ (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), ψ (p : ZMod r) := by
      unfold maskSumA
      have h1 := (Finset.sum_filter_add_sum_filter_not ((Finset.Ioc M₁ M₂).filter Nat.Prime)
        (fun p => Nat.Coprime p t) (fun p => ψ (p : ZMod r))).symm
      have hf1 : ((Finset.Ioc M₁ M₂).filter Nat.Prime).filter (fun p => Nat.Coprime p t) =
          (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ Nat.Coprime p t) := by
        ext p; simp only [Finset.mem_filter]; tauto
      have hf2 : ((Finset.Ioc M₁ M₂).filter Nat.Prime).filter (fun p => ¬ Nat.Coprime p t) =
          (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t) := by
        ext p; simp only [Finset.mem_filter]; tauto
      rwa [hf1, hf2] at h1
    have heq : maskSumA (Finset.Ioc M₁ M₂) t ψ -
        ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r) =
        -(∑ p ∈ (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t),
          ψ (p : ZMod r)) := by
      linear_combination -hsplit
    rw [heq, norm_neg]
    have hsub : (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t) ⊆ t.primeFactors := by
      intro p hp
      obtain ⟨_, hpP, hncop⟩ := Finset.mem_filter.mp hp
      have hdvd : p ∣ t := by
        by_contra hndvd
        exact hncop (hpP.coprime_iff_not_dvd.mpr hndvd)
      exact Nat.mem_primeFactors.mpr ⟨hpP, hdvd, by omega⟩
    calc ‖∑ p ∈ (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), ψ (p : ZMod r)‖
        ≤ ∑ p ∈ (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), ‖ψ (p : ZMod r)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p ∈ (Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => ψ.norm_le_one _
      _ = (((Finset.Ioc M₁ M₂).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t)).card : ℝ) := by simp
      _ ≤ (t.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ Real.log (t : ℝ) / Real.log 2 := primeFactors_card_le_log ht
  have hunmask :
      ‖∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r)‖ ≤
      (r.totient : ℝ) *
        (ChenCore.primeAPError (M₂ : ℝ) r +
          if M₁ = 0 then 0 else ChenCore.primeAPError (M₁ : ℝ) r) := by
    by_cases hM : M₁ ≤ M₂
    · have hIoc : (Finset.Ioc M₁ M₂).filter Nat.Prime =
          (Finset.Icc 1 M₂).filter Nat.Prime \ (Finset.Icc 1 M₁).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
        by_cases hp : p.Prime <;> simp [hp]; omega
      have hsubI : (Finset.Icc 1 M₁).filter Nat.Prime ⊆ (Finset.Icc 1 M₂).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hM)
      have hdiff_sum :
          ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r) =
          (∑ p ∈ (Finset.Icc 1 M₂).filter Nat.Prime, ψ (p : ZMod r)) -
          (∑ p ∈ (Finset.Icc 1 M₁).filter Nat.Prime, ψ (p : ZMod r)) := by
        rw [hIoc, Finset.sum_sdiff_eq_sub hsubI]
      rw [hdiff_sum]
      have h2 := norm_prime_sum_le_totient_mul_error M₂ hr hψ
      by_cases hM1 : M₁ = 0
      · subst hM1
        simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.filter_empty, Finset.sum_empty,
          sub_zero, ↓reduceIte, add_zero]
        exact h2
      · rw [ite_eq_right hM1]
        have h1 := norm_prime_sum_le_totient_mul_error M₁ hr hψ
        calc ‖(∑ p ∈ (Finset.Icc 1 M₂).filter Nat.Prime, ψ (p : ZMod r)) -
              (∑ p ∈ (Finset.Icc 1 M₁).filter Nat.Prime, ψ (p : ZMod r))‖
            ≤ ‖∑ p ∈ (Finset.Icc 1 M₂).filter Nat.Prime, ψ (p : ZMod r)‖ +
              ‖∑ p ∈ (Finset.Icc 1 M₁).filter Nat.Prime, ψ (p : ZMod r)‖ := norm_sub_le _ _
          _ ≤ (r.totient : ℝ) * ChenCore.primeAPError (M₂ : ℝ) r +
              (r.totient : ℝ) * ChenCore.primeAPError (M₁ : ℝ) r := (add_le_add h2 h1)
          _ = (r.totient : ℝ) *
                (ChenCore.primeAPError (M₂ : ℝ) r + ChenCore.primeAPError (M₁ : ℝ) r) := by ring
    · have hempty : Finset.Ioc M₁ M₂ = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hempty, Finset.filter_empty, Finset.sum_empty, norm_zero]
      have hnn1 : 0 ≤ ChenCore.primeAPError (M₂ : ℝ) r := ChenCore.primeAPError_nonneg _ _
      have hnn2 : 0 ≤ (if M₁ = 0 then (0 : ℝ) else ChenCore.primeAPError (M₁ : ℝ) r) := by
        split_ifs
        · exact le_rfl
        · exact ChenCore.primeAPError_nonneg _ _
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg hnn1 hnn2)
  have htri : ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ ≤
      ‖∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r)‖ +
      ‖maskSumA (Finset.Ioc M₁ M₂) t ψ -
        ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r)‖ := by
    have h := norm_add_le
      (∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r))
      (maskSumA (Finset.Ioc M₁ M₂) t ψ -
        ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, ψ (p : ZMod r))
    simpa only [add_sub_cancel] using h
  linarith

theorem norm_maskSumB_le (K : ℕ) (b : ℕ → ℝ) (t : ℕ) {C_b : ℝ} (hCb : 0 ≤ C_b)
    (hb : ∀ n ∈ Finset.Icc 1 K, |b n| ≤ C_b) {r : ℕ} (ψ : DirichletCharacter ℂ r) :
    ‖maskSumB K b t ψ‖ ≤ C_b * (K : ℝ) := by
  unfold maskSumB
  calc ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n t), (b n : ℂ) * ψ (n : ZMod r)‖
      ≤ ∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n t), ‖(b n : ℂ) * ψ (n : ZMod r)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n t), C_b := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ψ.norm_le_one _)).trans
          (hb n (Finset.mem_filter.mp hn).1)
    _ ≤ ∑ _n ∈ Finset.Icc 1 K, C_b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hCb)
    _ = C_b * (K : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### 4. Multiplicative large sieve wrapper and bilinear bound -/

private lemma mult_large_sieve_Icc (L Q : ℕ) (c : ℕ → ℂ) :
    (∑ r ∈ Finset.Icc 1 Q,
      ((r : ℝ) / (r.totient : ℝ)) *
      ∑ ψ : DirichletCharacter ℂ r,
        if ψ.IsPrimitive then ‖∑ k ∈ Finset.Icc 1 L, c k * ψ (k : ZMod r)‖ ^ 2 else 0) ≤
    (Real.pi * (L : ℝ) + (Q : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 L, ‖c k‖ ^ 2 := by
  have hIco : Finset.Ico 1 (1 + L) = Finset.Icc 1 L := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hmls := Conjectures.Goldbach.MultiplicativeLargeSieve 1 L Q c
  simp_rw [hIco] at hmls
  have hreindex :
      (∑ q ∈ Finset.range Q,
        ((q + 1 : ℝ) / (Nat.totient (q + 1) : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ (q + 1),
          if ψ.IsPrimitive then ‖∑ k ∈ Finset.Icc 1 L, c k * ψ (k : ZMod (q + 1))‖ ^ 2 else 0) =
      (∑ r ∈ Finset.Icc 1 Q,
        ((r : ℝ) / (r.totient : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ r,
          if ψ.IsPrimitive then ‖∑ k ∈ Finset.Icc 1 L, c k * ψ (k : ZMod r)‖ ^ 2 else 0) := by
    have h := Conjectures.Goldbach.MultiplicativeLargeSieve_aux.sum_range_add_one Q
      (fun r => ((r : ℝ) / (r.totient : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ r,
          if ψ.IsPrimitive then ‖∑ k ∈ Finset.Icc 1 L, c k * ψ (k : ZMod r)‖ ^ 2 else 0)
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    rfl
  rwa [hreindex] at hmls

private lemma sq_sum_le_of_mul_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  nlinarith [sq_nonneg (a - b)]

private lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine sq_sum_le_of_mul_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  rw [Real.sq_sqrt (add_nonneg hx hy), add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have : 0 ≤ 2 * Real.sqrt x * Real.sqrt y := by positivity
  linarith

theorem large_sieve_bilinear_bound (M₁ M₂ M K t Rtop : ℕ) (b : ℕ → ℝ) {C_b : ℝ}
    (hM₂ : M₂ ≤ M) (hCb : 0 ≤ C_b) (hb : ∀ n ∈ Finset.Icc 1 K, |b n| ≤ C_b) :
    ∑ r ∈ Finset.Icc 1 Rtop,
      ((r : ℝ) / (r.totient : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
        ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖ ≤
    C_b * (4 * (M : ℝ) * (K : ℝ) +
      2 * (Rtop : ℝ) * (M : ℝ) * Real.sqrt (K : ℝ) +
      2 * (Rtop : ℝ) * Real.sqrt (M : ℝ) * (K : ℝ) +
      (Rtop : ℝ) ^ 2 * Real.sqrt ((M : ℝ) * (K : ℝ))) := by
  let aC : ℕ → ℂ := fun k =>
    if k ∈ Finset.Ioc M₁ M₂ ∧ k.Prime ∧ Nat.Coprime k t then 1 else 0
  let bC : ℕ → ℂ := fun k => if Nat.Coprime k t then (b k : ℂ) else 0
  have hA_eq : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r),
      maskSumA (Finset.Ioc M₁ M₂) t ψ = ∑ k ∈ Finset.Icc 1 M, aC k * ψ (k : ZMod r) := by
    intro r ψ
    unfold maskSumA
    have h1 : (Finset.Ioc M₁ M₂).filter (fun m => m.Prime ∧ Nat.Coprime m t) =
        (Finset.Icc 1 M).filter (fun m => m ∈ Finset.Ioc M₁ M₂ ∧ m.Prime ∧ Nat.Coprime m t) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      by_cases hp : m.Prime <;> by_cases hcop : Nat.Coprime m t <;> simp [hp, hcop]; omega
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [aC]
    split_ifs <;> simp
  have hB_eq : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r),
      maskSumB K b t ψ = ∑ k ∈ Finset.Icc 1 K, bC k * ψ (k : ZMod r) := by
    intro r ψ
    unfold maskSumB
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [bC]
    split_ifs <;> simp
  let SA : ℕ → ℝ := fun r =>
    ∑ ψ : DirichletCharacter ℂ r,
      if ψ.IsPrimitive then ‖∑ k ∈ Finset.Icc 1 M, aC k * ψ (k : ZMod r)‖ ^ 2 else 0
  let SB : ℕ → ℝ := fun r =>
    ∑ ψ : DirichletCharacter ℂ r,
      if ψ.IsPrimitive then ‖∑ k ∈ Finset.Icc 1 K, bC k * ψ (k : ZMod r)‖ ^ 2 else 0
  have hSA_nn : ∀ r, 0 ≤ SA r := fun r =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hSB_nn : ∀ r, 0 ≤ SB r := fun r =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hinner_cs : ∀ r : ℕ,
      (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
        ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖) ≤
      Real.sqrt (SA r) * Real.sqrt (SB r) := by
    intro r
    let P := (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive
    have hsubP : (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1) ⊆ P := by
      intro ψ hψ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hψ).2.1⟩
    have hstep1 :
        (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
            (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖) ≤
        ∑ ψ ∈ P, ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubP (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P
      (fun ψ => ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖)
      (fun ψ => ‖maskSumB K b t ψ‖)
    have hSA_eq : ∑ ψ ∈ P, ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ ^ 2 = SA r := by
      dsimp [P, SA]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      split_ifs <;> simp [hA_eq]
    have hSB_eq : ∑ ψ ∈ P, ‖maskSumB K b t ψ‖ ^ 2 = SB r := by
      dsimp [P, SB]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      split_ifs <;> simp [hB_eq]
    rw [hSA_eq, hSB_eq] at hcs
    have hsq : (∑ ψ ∈ P, ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖) ^ 2 ≤
        (Real.sqrt (SA r) * Real.sqrt (SB r)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hSA_nn r), Real.sq_sqrt (hSB_nn r)]
      exact hcs
    exact hstep1.trans (sq_sum_le_of_mul_sq
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsq)
  have houter_cs :
      (∑ r ∈ Finset.Icc 1 Rtop,
        ((r : ℝ) / (r.totient : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
            (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖) ≤
      Real.sqrt (∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SA r) *
      Real.sqrt (∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SB r) := by
    have hstep1 :
        (∑ r ∈ Finset.Icc 1 Rtop,
          ((r : ℝ) / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖) ≤
        ∑ r ∈ Finset.Icc 1 Rtop,
          Real.sqrt (((r : ℝ) / (r.totient : ℝ)) * SA r) *
          Real.sqrt (((r : ℝ) / (r.totient : ℝ)) * SB r) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hw : 0 ≤ (r : ℝ) / (r.totient : ℝ) := by positivity
      calc ((r : ℝ) / (r.totient : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
              ‖maskSumA (Finset.Ioc M₁ M₂) t ψ‖ * ‖maskSumB K b t ψ‖
          ≤ ((r : ℝ) / (r.totient : ℝ)) * (Real.sqrt (SA r) * Real.sqrt (SB r)) :=
            mul_le_mul_of_nonneg_left (hinner_cs r) hw
        _ = (Real.sqrt ((r : ℝ) / (r.totient : ℝ)) * Real.sqrt (SA r)) *
            (Real.sqrt ((r : ℝ) / (r.totient : ℝ)) * Real.sqrt (SB r)) := by
            have hsqw := Real.mul_self_sqrt hw
            calc ((r : ℝ) / (r.totient : ℝ)) * (Real.sqrt (SA r) * Real.sqrt (SB r))
                = (Real.sqrt ((r : ℝ) / (r.totient : ℝ)) * Real.sqrt ((r : ℝ) / (r.totient : ℝ))) *
                    (Real.sqrt (SA r) * Real.sqrt (SB r)) := by rw [hsqw]
              _ = _ := by ring
        _ = Real.sqrt (((r : ℝ) / (r.totient : ℝ)) * SA r) *
            Real.sqrt (((r : ℝ) / (r.totient : ℝ)) * SB r) := by
            rw [Real.sqrt_mul hw, Real.sqrt_mul hw]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Rtop)
      (fun r => Real.sqrt (((r : ℝ) / (r.totient : ℝ)) * SA r))
      (fun r => Real.sqrt (((r : ℝ) / (r.totient : ℝ)) * SB r))
    have hsqA : ∑ r ∈ Finset.Icc 1 Rtop, Real.sqrt (((r : ℝ) / (r.totient : ℝ)) * SA r) ^ 2 =
        ∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SA r :=
      Finset.sum_congr rfl fun r _ => Real.sq_sqrt (mul_nonneg (by positivity) (hSA_nn r))
    have hsqB : ∑ r ∈ Finset.Icc 1 Rtop, Real.sqrt (((r : ℝ) / (r.totient : ℝ)) * SB r) ^ 2 =
        ∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SB r :=
      Finset.sum_congr rfl fun r _ => Real.sq_sqrt (mul_nonneg (by positivity) (hSB_nn r))
    rw [hsqA, hsqB] at hcs
    have hnnA : 0 ≤ ∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SA r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (hSA_nn r)
    have hnnB : 0 ≤ ∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SB r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (hSB_nn r)
    have hsq :
        (∑ r ∈ Finset.Icc 1 Rtop,
          Real.sqrt (((r : ℝ) / (r.totient : ℝ)) * SA r) *
          Real.sqrt (((r : ℝ) / (r.totient : ℝ)) * SB r)) ^ 2 ≤
        (Real.sqrt (∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SA r) *
          Real.sqrt (∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SB r)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnnA, Real.sq_sqrt hnnB]
      exact hcs
    exact hstep1.trans (sq_sum_le_of_mul_sq
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsq)
  have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hl2A : ∑ k ∈ Finset.Icc 1 M, ‖aC k‖ ^ 2 ≤ (M : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 M, ‖aC k‖ ^ 2
        ≤ ∑ _k ∈ Finset.Icc 1 M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp [aC]
          split_ifs <;> norm_num
      _ = (M : ℝ) := by simp
  have hl2B : ∑ k ∈ Finset.Icc 1 K, ‖bC k‖ ^ 2 ≤ C_b ^ 2 * (K : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 K, ‖bC k‖ ^ 2
        ≤ ∑ _k ∈ Finset.Icc 1 K, C_b ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          dsimp [bC]
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs]
            have hbk := hb k hk
            nlinarith [abs_nonneg (b k)]
          · simp; positivity
      _ = C_b ^ 2 * (K : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hlsA : ∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SA r ≤
      (4 * (M : ℝ) + (Rtop : ℝ) ^ 2) * (M : ℝ) := by
    have h1 := mult_large_sieve_Icc M Rtop aC
    have h2 : Real.pi * (M : ℝ) + (Rtop : ℝ) ^ 2 ≤ 4 * (M : ℝ) + (Rtop : ℝ) ^ 2 := by
      have : Real.pi * (M : ℝ) ≤ 4 * (M : ℝ) := mul_le_mul_of_nonneg_right hpi4 (Nat.cast_nonneg M)
      linarith
    exact h1.trans (mul_le_mul h2 hl2A (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hlsB : ∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SB r ≤
      (4 * (K : ℝ) + (Rtop : ℝ) ^ 2) * (C_b ^ 2 * (K : ℝ)) := by
    have h1 := mult_large_sieve_Icc K Rtop bC
    have h2 : Real.pi * (K : ℝ) + (Rtop : ℝ) ^ 2 ≤ 4 * (K : ℝ) + (Rtop : ℝ) ^ 2 := by
      have : Real.pi * (K : ℝ) ≤ 4 * (K : ℝ) := mul_le_mul_of_nonneg_right hpi4 (Nat.cast_nonneg K)
      linarith
    exact h1.trans (mul_le_mul h2 hl2B (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hsqA_le : Real.sqrt (∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SA r) ≤
      (2 * Real.sqrt (M : ℝ) + (Rtop : ℝ)) * Real.sqrt (M : ℝ) := by
    calc Real.sqrt (∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SA r)
        ≤ Real.sqrt ((4 * (M : ℝ) + (Rtop : ℝ) ^ 2) * (M : ℝ)) := Real.sqrt_le_sqrt hlsA
      _ = Real.sqrt (4 * (M : ℝ) + (Rtop : ℝ) ^ 2) * Real.sqrt (M : ℝ) :=
          Real.sqrt_mul (by positivity) _
      _ ≤ (Real.sqrt (4 * (M : ℝ)) + Real.sqrt ((Rtop : ℝ) ^ 2)) * Real.sqrt (M : ℝ) :=
          mul_le_mul_of_nonneg_right (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity))
            (Real.sqrt_nonneg _)
      _ = (2 * Real.sqrt (M : ℝ) + (Rtop : ℝ)) * Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            Real.sqrt_sq (Nat.cast_nonneg Rtop)]
  have hsqB_le : Real.sqrt (∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SB r) ≤
      C_b * (2 * Real.sqrt (K : ℝ) + (Rtop : ℝ)) * Real.sqrt (K : ℝ) := by
    calc Real.sqrt (∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SB r)
        ≤ Real.sqrt ((4 * (K : ℝ) + (Rtop : ℝ) ^ 2) * (C_b ^ 2 * (K : ℝ))) := Real.sqrt_le_sqrt hlsB
      _ = Real.sqrt (4 * (K : ℝ) + (Rtop : ℝ) ^ 2) * (Real.sqrt (C_b ^ 2) * Real.sqrt (K : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg C_b)]
      _ ≤ (Real.sqrt (4 * (K : ℝ)) + Real.sqrt ((Rtop : ℝ) ^ 2)) * (C_b * Real.sqrt (K : ℝ)) := by
          rw [Real.sqrt_sq hCb]
          exact mul_le_mul_of_nonneg_right
            (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)) (by positivity)
      _ = C_b * (2 * Real.sqrt (K : ℝ) + (Rtop : ℝ)) * Real.sqrt (K : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            Real.sqrt_sq (Nat.cast_nonneg Rtop)]
          ring
  refine houter_cs.trans ?_
  calc Real.sqrt (∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SA r) *
        Real.sqrt (∑ r ∈ Finset.Icc 1 Rtop, ((r : ℝ) / (r.totient : ℝ)) * SB r)
      ≤ ((2 * Real.sqrt (M : ℝ) + (Rtop : ℝ)) * Real.sqrt (M : ℝ)) *
        (C_b * (2 * Real.sqrt (K : ℝ) + (Rtop : ℝ)) * Real.sqrt (K : ℝ)) :=
        mul_le_mul hsqA_le hsqB_le (Real.sqrt_nonneg _) (by positivity)
    _ = C_b * (4 * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) +
        2 * (Rtop : ℝ) * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * Real.sqrt (K : ℝ) +
        2 * (Rtop : ℝ) * Real.sqrt (M : ℝ) * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) +
        (Rtop : ℝ) ^ 2 * (Real.sqrt (M : ℝ) * Real.sqrt (K : ℝ))) := by ring
    _ = C_b * (4 * (M : ℝ) * (K : ℝ) +
        2 * (Rtop : ℝ) * (M : ℝ) * Real.sqrt (K : ℝ) +
        2 * (Rtop : ℝ) * Real.sqrt (M : ℝ) * (K : ℝ) +
        (Rtop : ℝ) ^ 2 * Real.sqrt ((M : ℝ) * (K : ℝ))) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg M), Real.mul_self_sqrt (Nat.cast_nonneg K),
          ← Real.sqrt_mul (Nat.cast_nonneg M)]

end ConvBV
