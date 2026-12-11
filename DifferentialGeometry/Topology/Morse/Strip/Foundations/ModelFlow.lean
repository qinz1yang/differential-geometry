module

public import DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology.Morse.Strip.Foundations

open DifferentialGeometry.Topology.Morse.Attachment.ModelCell
  (morseNorm morseNormalForm negPart posPart recombine recombine_decompose morseNormalForm_split)

variable {n k : ℕ} (hk : k ≤ n)

theorem model_flow_scaling {r₀ R t : ℝ} (hr₀ : 0 < r₀)
    {γ : ℝ → Morse.MorseModel n}
    (hγ : ∀ s ∈ uIcc 0 t, HasDerivAt γ (modelField k r₀ (γ s)) s)
    (hnorm : ∀ s ∈ uIcc 0 t, morseNorm n (γ s) ≤ R) :
    ∃ l : ℝ, 0 < l ∧ (0 ≤ t → 1 ≤ l) ∧ (t ≤ 0 → l ≤ 1) ∧
      (t ≤ 0 → l ≤ Real.exp ((R ^ 2 + r₀ ^ 2)⁻¹ * t)) ∧
      γ t = recombine hk (l • negPart hk (γ 0)) (l⁻¹ • posPart hk (γ 0)) := by
  set a := min 0 t with ha
  set b := max 0 t with hb
  have hab : a ≤ b := min_le_max
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have haeq : a = min 0 t := rfl
  have hbeq : b = max 0 t := rfl
  have hΘ : ContinuousOn (fun s => theta r₀ (γ s)) (Icc a b) :=
    (continuous_theta hr₀).comp_continuousOn (HasDerivAt.continuousOn hγ)
  set Θ' : ℝ → ℝ := fun s => theta r₀ (γ ((projIcc a b hab s : Icc a b) : ℝ))
    with hΘ'def
  have hΘ'c : Continuous Θ' :=
    hΘ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s => Subtype.mem _
  have hΘ'eq : ∀ s ∈ Icc a b, Θ' s = theta r₀ (γ s) := by
    intro s hs
    simp only [hΘ'def, projIcc_of_mem hab hs]
  have hΘ'nn : ∀ s, 0 ≤ Θ' s := fun s => (theta_pos hr₀ _).le
  set F : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, Θ' u with hFdef
  have hF : ∀ s, HasDerivAt F (Θ' s) s := fun s =>
    (hΘ'c.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hu : ∀ s ∈ Icc a b,
      HasDerivAt (fun s => Real.exp (-F s) • negPart hk (γ s)) 0 s := by
    intro s hs
    have h1 := ((hF s).neg.exp).smul (hasDerivAt_negPart_curve hk hγ hs)
    convert h1 using 1
    rw [hΘ'eq s hs]
    module
  have hu_const := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hu)
    (fun s hs => (hu s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  have hu_t : Real.exp (-F t) • negPart hk (γ t) = negPart hk (γ 0) := by
    have := (hu_const t ht).trans (hu_const 0 h0).symm
    simpa [hF0] using this
  have hv : ∀ s ∈ Icc a b,
      HasDerivAt (fun s => Real.exp (F s) • posPart hk (γ s)) 0 s := by
    intro s hs
    have h1 := ((hF s).exp).smul (hasDerivAt_posPart_curve hk hγ hs)
    convert h1 using 1
    rw [hΘ'eq s hs]
    module
  have hv_const := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hv)
    (fun s hs => (hv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  have hv_t : Real.exp (F t) • posPart hk (γ t) = posPart hk (γ 0) := by
    have := (hv_const t ht).trans (hv_const 0 h0).symm
    simpa [hF0] using this
  refine ⟨Real.exp (F t), Real.exp_pos _, ?_, ?_, ?_, ?_⟩
  · intro ht0
    exact Real.one_le_exp (intervalIntegral.integral_nonneg ht0 fun u _ => hΘ'nn u)
  · intro ht0
    rw [Real.exp_le_one_iff, hFdef]
    simp only
    rw [intervalIntegral.integral_symm]
    exact neg_nonpos.2 (intervalIntegral.integral_nonneg ht0 fun u _ => hΘ'nn u)
  · intro ht0
    have hθ : ∀ s ∈ Icc a b, (R ^ 2 + r₀ ^ 2)⁻¹ ≤ Θ' s := by
      intro s hs
      rw [hΘ'eq s hs]
      exact theta_ge_of_le hr₀ (hnorm s hs)
    have hbound := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
      (fun s _ => (hF s).continuousAt.continuousWithinAt)
      (fun s _ => (hF s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hF s).deriv]
        exact hθ s (interior_subset hs))
    have hbound' := hbound t ht 0 h0 ht0
    rw [hF0] at hbound'
    rw [Real.exp_le_exp]
    linarith only [hbound']
  · have hneg : negPart hk (γ t) = Real.exp (F t) • negPart hk (γ 0) := by
      rw [← hu_t, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    have hpos : posPart hk (γ t) = (Real.exp (F t))⁻¹ • posPart hk (γ 0) := by
      rw [← hv_t, smul_smul, ← Real.exp_neg, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_smul]
    rw [← recombine_decompose hk (γ t), hneg, hpos]


theorem posPart_eq_zero_of_backward_bounded
    {r₀ R c : ℝ} (hr₀ : 0 < r₀) {γ : ℝ → Morse.MorseModel n}
    (hγ : ∀ t, t ≤ 0 → HasDerivAt γ (modelField k r₀ (γ t)) t)
    (hnorm : ∀ t, t ≤ 0 → morseNorm n (γ t) ≤ R)
    (hlevel : ∀ t, 0 ≤ t → morseNormalForm hk c (γ (-t)) < c) :
    posPart hk (γ 0) = 0 := by
  set u₀ := negPart hk (γ 0) with hu₀
  set v₀ := posPart hk (γ 0) with hv₀
  set θ₀ : ℝ := (R ^ 2 + r₀ ^ 2)⁻¹ with hθ₀
  have hθ₀pos : 0 < θ₀ := by positivity
  have hsc : ∀ t ≤ 0, ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l ≤ Real.exp (θ₀ * t) ∧
      γ t = recombine hk (l • u₀) (l⁻¹ • v₀) := by
    intro t ht
    have hγ' : ∀ s ∈ uIcc 0 t, HasDerivAt γ (modelField k r₀ (γ s)) s := by
      intro s hs
      rw [uIcc_of_ge ht] at hs
      exact hγ s hs.2
    have hnorm' : ∀ s ∈ uIcc 0 t, morseNorm n (γ s) ≤ R := by
      intro s hs
      rw [uIcc_of_ge ht] at hs
      exact hnorm s hs.2
    obtain ⟨l, hl0, -, hl1, hlexp, heq⟩ := model_flow_scaling hk hr₀ hγ' hnorm'
    exact ⟨l, hl0, hl1 ht, hlexp ht, heq⟩
  have hlt0 : ‖v₀‖ ^ 2 < ‖u₀‖ ^ 2 := by
    have h := hlevel 0 le_rfl
    rw [neg_zero, morseNormalForm_split hk c (γ 0), ← hu₀, ← hv₀] at h
    linarith only [h]
  have hu0pos : 0 < ‖u₀‖ ^ 2 := lt_of_le_of_lt (sq_nonneg _) hlt0
  have hkey : ∀ T : ℝ, 0 ≤ T → ‖v₀‖ ^ 2 * Real.exp (4 * θ₀ * T) < ‖u₀‖ ^ 2 := by
    intro T hT
    obtain ⟨l, hl0, hl1, hlexp, heq⟩ := hsc (-T) (neg_nonpos.2 hT)
    have hlev := hlevel T hT
    have hlev2 : morseNormalForm hk c (recombine hk (l • u₀) (l⁻¹ • v₀)) < c := by
      rw [← heq]
      exact hlev
    rw [morseNormalForm_split hk c, Attachment.ModelCell.negPart_recombine, Attachment.ModelCell.posPart_recombine] at hlev2
    have hlt : ‖l⁻¹ • v₀‖ ^ 2 < ‖l • u₀‖ ^ 2 := by linarith only [hlev2]
    have hnu : ‖l • u₀‖ ^ 2 = l ^ 2 * ‖u₀‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnv : ‖l⁻¹ • v₀‖ ^ 2 = (l ^ 2)⁻¹ * ‖v₀‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
    rw [hnu, hnv] at hlt
    have hl2 : 0 < l ^ 2 := by positivity
    have hE : Real.exp (4 * θ₀ * T) = Real.exp (2 * θ₀ * T) * Real.exp (2 * θ₀ * T) := by
      rw [← Real.exp_add]; ring_nf
    set E := Real.exp (2 * θ₀ * T) with hEdef
    have hEpos : 0 < E := Real.exp_pos _
    have hv : ‖v₀‖ ^ 2 < l ^ 2 * (l ^ 2 * ‖u₀‖ ^ 2) := by
      have := mul_lt_mul_of_pos_left hlt hl2
      rwa [← mul_assoc, mul_inv_cancel₀ hl2.ne', one_mul] at this
    have hEl : E * l ^ 2 ≤ 1 := by
      have hsq := mul_self_le_mul_self hl0.le hlexp
      calc
        E * l ^ 2 ≤ E * (Real.exp (θ₀ * (-T)) * Real.exp (θ₀ * (-T))) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hsq]) hEpos.le
        _ = 1 := by
          rw [hEdef, ← Real.exp_add, ← Real.exp_add,
            show 2 * θ₀ * T + (θ₀ * (-T) + θ₀ * (-T)) = 0 by ring, Real.exp_zero]
    rw [hE]
    have h2 : l ^ 2 * (l ^ 2 * ‖u₀‖ ^ 2) * (E * E) =
        (E * l ^ 2) * (E * l ^ 2) * ‖u₀‖ ^ 2 := by ring
    have h3 : (E * l ^ 2) * (E * l ^ 2) ≤ 1 := by
      have h0 : 0 ≤ E * l ^ 2 := by positivity
      nlinarith only [h0, hEl]
    have h4 : ‖v₀‖ ^ 2 * (E * E) < l ^ 2 * (l ^ 2 * ‖u₀‖ ^ 2) * (E * E) :=
      mul_lt_mul_of_pos_right hv (by positivity)
    rw [h2] at h4
    exact h4.trans_le (mul_le_of_le_one_left hu0pos.le h3)
  by_contra hne
  have hv0 : 0 < ‖v₀‖ ^ 2 := by
    have : 0 < ‖v₀‖ := norm_pos_iff.2 hne
    positivity
  set T : ℝ := ‖u₀‖ ^ 2 / (4 * θ₀ * ‖v₀‖ ^ 2) with hT
  have hT0 : 0 ≤ T := by positivity
  have h1 := hkey T hT0
  have h2 := Real.add_one_le_exp (4 * θ₀ * T)
  have h3 : 4 * θ₀ * T * ‖v₀‖ ^ 2 = ‖u₀‖ ^ 2 := by
    rw [hT]; field_simp
  have h4 := mul_le_mul_of_nonneg_left h2 hv0.le
  have h5 : ‖v₀‖ ^ 2 * (4 * θ₀ * T + 1) = ‖u₀‖ ^ 2 + ‖v₀‖ ^ 2 := by
    rw [← h3]; ring
  linarith only [h1, h4, h5, hv0]


end DifferentialGeometry.Topology.Morse.Strip.Foundations
