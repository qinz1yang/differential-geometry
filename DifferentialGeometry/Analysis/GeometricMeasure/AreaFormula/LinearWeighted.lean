/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Linear

@[expose] public section

open Function MeasureTheory Module Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

noncomputable section

theorem measurePreserving_linearMap_normDet_smul
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) (hL : Injective L) :
    MeasurePreserving L
      (ENNReal.ofReal L.normDet • μHE[finrank ℝ E])
      (μHE[finrank ℝ E].restrict (range L)) := by
  have hker : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hL
  have hemb : MeasurableEmbedding L :=
    (LinearMap.isClosedEmbedding_of_injective hker).measurableEmbedding
  refine ⟨hemb.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, Measure.smul_apply,
    Measure.restrict_apply hs]
  simp only [smul_eq_mul]
  rw [← L.euclideanHausdorffMeasure_image (L ⁻¹' s)]
  exact congrArg _ Set.image_preimage_eq_inter_range

theorem weighted_linear_area_formula
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) (hL : Injective L) {A : Set E} (hA : MeasurableSet A)
    (g : F → ℝ≥0∞) :
    ∫⁻ y in L '' A, g y ∂μHE[finrank ℝ E] =
      ENNReal.ofReal L.normDet * ∫⁻ x in A, g (L x) ∂μHE[finrank ℝ E] := by
  let c : ℝ≥0∞ := ENNReal.ofReal L.normDet
  let μE : Measure E := μHE[finrank ℝ E]
  let μF : Measure F := μHE[finrank ℝ E]
  have hemb : MeasurableEmbedding L :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hL)).measurableEmbedding
  have hpres : MeasurePreserving L (c • μE) (μF.restrict (range L)) := by
    simpa [c, μE, μF] using measurePreserving_linearMap_normDet_smul L hL
  have hLA : MeasurableSet (L '' A) := hemb.measurableSet_image' hA
  calc
    ∫⁻ y in L '' A, g y ∂μF = ∫⁻ y in L '' A, g y ∂(μF.restrict (range L)) := by
      rw [Measure.restrict_restrict hLA, inter_eq_left.2 (image_subset_range L A)]
    _ = ∫⁻ x in A, g (L x) ∂(c • μE) :=
      (hpres.setLIntegral_comp_emb hemb g A).symm
    _ = c * ∫⁻ x in A, g (L x) ∂μE := by
      simp [smul_eq_mul]
    _ = ENNReal.ofReal L.normDet *
        ∫⁻ x in A, g (L x) ∂μHE[finrank ℝ E] := by
      rfl

end

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
