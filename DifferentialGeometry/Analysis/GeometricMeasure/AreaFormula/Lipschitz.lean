/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Critical

@[expose] public section

open Function MeasureTheory Module Set Filter
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

noncomputable section

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def regularSet (f : E → F) : Set E :=
  {x | DifferentiableAt ℝ f x ∧ Injective (fderiv ℝ f x)}

end

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace F] [BorelSpace F] in
theorem measurableSet_regularSet (f : E → F) : MeasurableSet (regularSet f) := by
  have he : regularSet f = {x | DifferentiableAt ℝ f x} ∩
      {x | areaJacobian f x = 0}ᶜ := by
    ext x
    simp [regularSet, areaJacobian_eq_zero_iff_not_injective]
  rw [he]
  exact (measurableSet_of_differentiableAt ℝ f).inter
    (measurableSet_eq_fun (measurable_areaJacobian f) measurable_const).compl

theorem image_nondifferentiable_eq_zero {f : E → F} {K : ℝ≥0}
    (hL : LipschitzWith K f) :
    μHE[finrank ℝ E] (f '' {x | ¬ DifferentiableAt ℝ f x}) = 0 := by
  have hz : (μHE[finrank ℝ E] : Measure E) {x | ¬ DifferentiableAt ℝ f x} = 0 := by
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact ae_iff.mp (hL.ae_differentiableAt (μ := volume))
  have hle :=
    (hL.lipschitzOnWith (s := {x | ¬ DifferentiableAt ℝ f x})).euclideanHausdorffMeasure_image_le
      (finrank ℝ E)
  rw [hz, mul_zero] at hle
  exact le_antisymm hle bot_le

theorem image_compl_regularSet_eq_zero {f : E → F} {K : ℝ≥0}
    (hL : LipschitzWith K f) (s : Set E) :
    μHE[finrank ℝ E] (f '' (s \ regularSet f)) = 0 := by
  apply measure_mono_null _ (measure_union_null
    (image_nondifferentiable_eq_zero hL) (area_image_criticalSet_eq_zero f))
  rintro _ ⟨x, hx, rfl⟩
  by_cases hd : DifferentiableAt ℝ f x
  · exact Or.inr ⟨x, ⟨hd, fun hi ↦ hx.2 ⟨hd, hi⟩⟩, rfl⟩
  · exact Or.inl ⟨x, hd, rfl⟩

theorem image_ae_eq_image_regularSet {f : E → F} {K : ℝ≥0}
    (hL : LipschitzWith K f) (s : Set E) :
    f '' s =ᵐ[μHE[finrank ℝ E]] f '' (s ∩ regularSet f) := by
  apply ae_eq_set.mpr
  constructor
  · apply measure_mono_null _ (image_compl_regularSet_eq_zero hL s)
    rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun hr ↦ hn ⟨x, ⟨hx, hr⟩, rfl⟩⟩, rfl⟩
  · rw [sdiff_eq_empty.mpr (image_mono inter_subset_left), measure_empty]

omit [MeasurableSpace F] [BorelSpace F] in
theorem lintegral_areaJacobian_inter_regularSet {f : E → F} {K : ℝ≥0}
    (hL : LipschitzWith K f) {s : Set E} (hs : MeasurableSet s) (w : E → ℝ≥0∞) :
    (∫⁻ x in s ∩ regularSet f, ENNReal.ofReal (areaJacobian f x) * w x ∂volume) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) * w x ∂volume := by
  rw [← lintegral_indicator (hs.inter (measurableSet_regularSet f)),
    ← lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [hL.ae_differentiableAt (μ := volume)] with x hd
  by_cases hx : x ∈ s
  · by_cases hr : x ∈ regularSet f
    · simp only [indicator_of_mem hx,
        indicator_of_mem (show x ∈ s ∩ regularSet f from ⟨hx, hr⟩)]
    · have hz : areaJacobian f x = 0 :=
        (areaJacobian_eq_zero_iff_not_injective f x).mpr (fun hi ↦ hr ⟨hd, hi⟩)
      simp [hx, hr, hz]
  · simp [hx]

theorem weighted_area_formula_lipschitz_injOn {f : E → F} {K : ℝ≥0}
    (hL : LipschitzWith K f) {s : Set E} (hs : MeasurableSet s)
    (hi : InjOn f s) (g : F → ℝ≥0∞) :
    (∫⁻ y in f '' s, g y ∂μHE[finrank ℝ E]) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) * g (f x) ∂volume := by
  calc
    _ = ∫⁻ y in f '' (s ∩ regularSet f), g y ∂μHE[finrank ℝ E] :=
      setLIntegral_congr (image_ae_eq_image_regularSet hL s)
    _ = ∫⁻ x in s ∩ regularSet f,
        ENNReal.ofReal (areaJacobian f x) * g (f x) ∂volume :=
      weighted_area_formula_volume_of_injective_derivative
        (hs.inter (measurableSet_regularSet f)) (fun _ hx ↦ hx.2.1)
        (fun _ hx ↦ hx.2.2) (hi.mono inter_subset_left) g
    _ = _ := lintegral_areaJacobian_inter_regularSet hL hs _

theorem injective_area_formula_lipschitz {f : E → F} {K : ℝ≥0}
    (hL : LipschitzWith K f) {s : Set E} (hs : MeasurableSet s) (hi : InjOn f s) :
    μHE[finrank ℝ E] (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) ∂volume := by
  simpa only [setLIntegral_one, mul_one] using
    weighted_area_formula_lipschitz_injOn hL hs hi (fun _ ↦ 1)

end

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
