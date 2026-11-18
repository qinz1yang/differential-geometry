/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Injective
public import DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Measure.AEMeasurable

@[expose] public section

open Function MeasureTheory Module Set Filter
open scoped ENNReal NNReal Bundle Manifold

namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

theorem injective_area_formula_areaJacobian
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hreg : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hinj : InjOn f s) :
    μHE[finrank ℝ E] (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) ∂μHE[finrank ℝ E] := by
  simpa only [areaJacobian] using
    injective_area_formula_of_injective_derivative hs
      (fun x hx ↦ (hf x hx).hasFDerivAt.hasFDerivWithinAt) hreg hinj

private theorem restrict_map_withDensity_areaJacobian_eq
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hreg : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hinj : InjOn f s) :
    Measure.map (s.domRestrict f)
      ((μHE[finrank ℝ E].withDensity (fun x ↦ ENNReal.ofReal (areaJacobian f x))).comap
        (Subtype.val : s → E)) = μHE[finrank ℝ E].restrict (f '' s) := by
  have hcont : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hemb := hcont.measurableEmbedding hs hinj
  have hsub := MeasurableEmbedding.subtype_coe hs
  ext t ht
  rw [Measure.map_apply hemb.measurable ht, hsub.comap_apply]
  let B : Set E := Subtype.val '' ((s.domRestrict f) ⁻¹' t)
  have hB : MeasurableSet B := hsub.measurableSet_image' (hemb.measurable ht)
  have hBs : B ⊆ s := by
    rintro x ⟨u, _, rfl⟩
    exact u.property
  change (μHE[finrank ℝ E].withDensity
    (fun x ↦ ENNReal.ofReal (areaJacobian f x))) B = _
  rw [withDensity_apply _ hB,
    ← injective_area_formula_areaJacobian hB (fun x hx ↦ hf x (hBs hx))
      (fun x hx ↦ hreg x (hBs hx)) (hinj.mono hBs), Measure.restrict_apply ht]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨hu, ⟨u, u.property, rfl⟩⟩
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨⟨x, hx⟩, hy, rfl⟩, rfl⟩

theorem weighted_area_formula_of_injective_derivative
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hreg : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hinj : InjOn f s)
    (g : F → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂μHE[finrank ℝ E] =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) * g (f x) ∂μHE[finrank ℝ E] := by
  have hcont : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  rw [← restrict_map_withDensity_areaJacobian_eq hs hf hreg hinj,
    (hcont.measurableEmbedding hs hinj).lintegral_map]
  change (∫⁻ x : s, (fun x : E ↦ g (f x)) x ∂
    ((μHE[finrank ℝ E].withDensity (fun x ↦ ENNReal.ofReal (areaJacobian f x))).comap
      (Subtype.val : s → E))) = _
  rw [lintegral_subtype_comap
    (μ := μHE[finrank ℝ E].withDensity (fun x ↦ ENNReal.ofReal (areaJacobian f x)))
    hs (fun x : E ↦ g (f x)),
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ _ _ hs]
  · rfl
  · simp only [eventually_true, ENNReal.ofReal_lt_top]
  · exact ((measurable_areaJacobian f).ennreal_ofReal).aemeasurable

theorem map_withDensity_areaJacobian_eq
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hreg : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hinj : InjOn f s) :
    Measure.map f ((μHE[finrank ℝ E].restrict s).withDensity
      (fun x ↦ ENNReal.ofReal (areaJacobian f x))) =
        μHE[finrank ℝ E].restrict (f '' s) := by
  let J : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (areaJacobian f x)
  let ν : Measure s := (μHE[finrank ℝ E].withDensity J).comap (Subtype.val : s → E)
  have hν : ν.map (Subtype.val : s → E) = (μHE[finrank ℝ E].restrict s).withDensity J := by
    dsimp only [ν]
    rw [map_comap_subtype_coe hs, restrict_withDensity hs]
  have hfm : AEMeasurable f (ν.map (Subtype.val : s → E)) := by
    rw [hν]
    apply AEMeasurable.mono_ac _ (withDensity_absolutelyContinuous _ _)
    exact (show ContinuousOn f s from
      fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt).aemeasurable hs
  rw [← hν, AEMeasurable.map_map_of_aemeasurable hfm measurable_subtype_coe.aemeasurable]
  exact restrict_map_withDensity_areaJacobian_eq hs hf hreg hinj

theorem weighted_area_formula_volume_of_injective_derivative
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hreg : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hinj : InjOn f s)
    (g : F → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂μHE[finrank ℝ E] =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) * g (f x) ∂volume := by
  simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
    weighted_area_formula_of_injective_derivative hs hf hreg hinj g

theorem integrableOn_image_iff_integrableOn_areaJacobian_smul
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hreg : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hinj : InjOn f s)
    (g : F → G) :
    IntegrableOn g (f '' s) μHE[finrank ℝ E] ↔
      IntegrableOn (fun x ↦ areaJacobian f x • g (f x)) s μHE[finrank ℝ E] := by
  have hcont : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  rw [IntegrableOn, ← restrict_map_withDensity_areaJacobian_eq hs hf hreg hinj,
    (hcont.measurableEmbedding hs hinj).integrable_map_iff]
  simp only [Set.domRestrict_eq, ← Function.comp_assoc, ENNReal.ofReal]
  rw [← (MeasurableEmbedding.subtype_coe hs).integrable_map_iff, map_comap_subtype_coe hs,
    restrict_withDensity hs, integrable_withDensity_iff_integrable_coe_smul₀]
  · simp_rw [IntegrableOn, Real.coe_toNNReal _ (show 0 ≤ areaJacobian f _ from (fderiv ℝ f _).normDet_nonneg), Function.comp_apply]
  · exact ((measurable_areaJacobian f).real_toNNReal).aemeasurable

theorem integral_area_formula_of_injective_derivative
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hreg : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hinj : InjOn f s)
    (g : F → G) :
    ∫ y in f '' s, g y ∂μHE[finrank ℝ E] =
      ∫ x in s, areaJacobian f x • g (f x) ∂μHE[finrank ℝ E] := by
  have hcont : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  rw [← restrict_map_withDensity_areaJacobian_eq hs hf hreg hinj,
    (hcont.measurableEmbedding hs hinj).integral_map]
  simp only [Set.domRestrict_apply, ← Function.comp_apply (f := g), ENNReal.ofReal]
  rw [← (MeasurableEmbedding.subtype_coe hs).integral_map, map_comap_subtype_coe hs,
    setIntegral_withDensity_eq_setIntegral_smul₀
      (((measurable_areaJacobian f).real_toNNReal).aemeasurable) _ hs]
  congr with x
  rw [NNReal.smul_def, Real.coe_toNNReal _ (show 0 ≤ areaJacobian f x from (fderiv ℝ f x).normDet_nonneg)]

theorem pullback_withDensity_areaJacobian_eq
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hreg : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hinj : InjOn f s)
    (w : F → ℝ≥0∞) :
    (((μHE[finrank ℝ E] : Measure F).withDensity w).comap (s.domRestrict f)).map
        (Subtype.val : s → E) =
      (μHE[finrank ℝ E].restrict s).withDensity
        (fun x ↦ ENNReal.ofReal (areaJacobian f x) * w (f x)) := by
  have hcont : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hemb := hcont.measurableEmbedding hs hinj
  have hsub := MeasurableEmbedding.subtype_coe hs
  ext t ht
  rw [hsub.map_apply, hemb.comap_apply]
  have himage : (s.domRestrict f) '' ((Subtype.val : s → E) ⁻¹' t) = f '' (t ∩ s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, x.property⟩, rfl⟩
    · rintro ⟨x, ⟨hxt, hxs⟩, rfl⟩
      exact ⟨⟨x, hxs⟩, hxt, rfl⟩
  have himagemeas : MeasurableSet (f '' (t ∩ s)) :=
    (ht.inter hs).image_of_continuousOn_injOn
      (hcont.mono inter_subset_right) (hinj.mono inter_subset_right)
  rw [himage, withDensity_apply _ himagemeas,
    weighted_area_formula_of_injective_derivative (ht.inter hs)
      (fun x hx ↦ hf x hx.2) (fun x hx ↦ hreg x hx.2)
      (hinj.mono inter_subset_right) w,
    withDensity_apply _ ht, Measure.restrict_restrict ht]

theorem _root_.DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.IsLocalParametrization.weighted_area_formula
    {r : ℕ∞} {M W : Set F} {D s : Set E} {f : E → F}
    (h : Submanifold.IsLocalParametrization r M D W f) (hr : 1 ≤ r)
    (hs : MeasurableSet s) (hsD : s ⊆ D) (g : F → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂μHE[finrank ℝ E] =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) * g (f x) ∂μHE[finrank ℝ E] := by
  apply weighted_area_formula_of_injective_derivative hs
  · intro x hx
    apply (h.contDiffOn.differentiableOn
      (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (show (0 : ℕ∞) < 1 by simp) hr)))
        x (hsD hx)).differentiableAt
    exact h.isOpen_source.mem_nhds (hsD hx)
  · exact fun x hx ↦ h.injective_fderiv (hsD hx)
  · exact h.injOn.mono hsD

theorem _root_.DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.IsLocalParametrization.area_formula
    {r : ℕ∞} {M W : Set F} {D s : Set E} {f : E → F}
    (h : Submanifold.IsLocalParametrization r M D W f) (hr : 1 ≤ r)
    (hs : MeasurableSet s) (hsD : s ⊆ D) :
    μHE[finrank ℝ E] (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) ∂volume := by
  simpa only [setLIntegral_one, mul_one,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
      h.weighted_area_formula hr hs hsD (fun _ ↦ 1)

theorem injective_regular_curve_area_formula
    {s : Set ℝ} {f : ℝ → F} (hs : MeasurableSet s)
    (hf : ∀ t ∈ s, DifferentiableAt ℝ f t)
    (hregular : ∀ t ∈ s, deriv f t ≠ 0) (hinj : InjOn f s) :
    μHE[1] (f '' s) = ∫⁻ t in s, ENNReal.ofReal ‖deriv f t‖ := by
  have hreg : ∀ t ∈ s, Injective (fderiv ℝ f t) := by
    intro t ht
    apply ((fderiv ℝ f t).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp
    have hnorm : (fderiv ℝ f t).normDet = ‖deriv f t‖ := by
      change areaJacobian f t = ‖deriv f t‖
      exact areaJacobian_curve_eq_norm_deriv f t
    rw [hnorm, norm_ne_zero_iff]
    exact hregular t ht
  simpa only [finrank_self, areaJacobian_curve_eq_norm_deriv, mul_one, setLIntegral_one] using
    weighted_area_formula_volume_of_injective_derivative hs hf hreg hinj (fun _ ↦ 1)

theorem injective_regular_curve_hausdorff_eq_pathELength
    {f : ℝ → F} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hregular : ∀ t ∈ Icc a b, deriv f t ≠ 0) (hinj : InjOn f (Icc a b)) :
    μHE[1] (f '' Icc a b) = Manifold.pathELength 𝓘(ℝ, F) f a b := by
  rw [injective_regular_curve_area_formula measurableSet_Icc hf hregular hinj,
    Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  change ENNReal.ofReal ‖deriv f t‖ = ‖mfderiv% f t 1‖ₑ
  have hone : NormedSpace.fromTangentSpace t
      (1 : TangentSpace 𝓘(ℝ, ℝ) t) = (1 : ℝ) := rfl
  rw [← fderiv_apply_one_eq_deriv, ofReal_norm,
    mfderiv_eq_fderiv, enorm_tangentSpace_vectorSpace]
  simp [hone]

end

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
