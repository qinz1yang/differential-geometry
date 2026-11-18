/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Noninjective

@[expose] public section

open Function MeasureTheory Module Set Filter
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem area_image_null_of_lipschitzOn {f : E → F} {K : ℝ≥0} {s : Set E}
    (hL : LipschitzOnWith K f s) (hz : volume s = 0) :
    μHE[finrank ℝ E] (f '' s) = 0 := by
  have h := hL.euclideanHausdorffMeasure_image_le (finrank ℝ E)
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hz, mul_zero] at h
  exact le_antisymm h bot_le

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem area_image_ae_eq_of_source_ae {f : E → F} {K : ℝ≥0}
    (hL : LipschitzWith K f) {s t : Set E} (hst : s =ᵐ[volume] t) :
    f '' s =ᵐ[μHE[finrank ℝ E]] f '' t := by
  apply ae_eq_set.mpr
  constructor
  · apply measure_mono_null _
      (area_image_null_of_lipschitzOn hL.lipschitzOnWith (ae_eq_set.mp hst).1)
    rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun ht ↦ hn ⟨x, ht, rfl⟩⟩, rfl⟩
  · apply measure_mono_null _
      (area_image_null_of_lipschitzOn hL.lipschitzOnWith (ae_eq_set.mp hst).2)
    rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun hs ↦ hn ⟨x, hs, rfl⟩⟩, rfl⟩

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem weightedFiberSum_ae_eq_of_set_ae {f : E → F} {K : ℝ≥0}
    (hL : LipschitzWith K f) {s t : Set E} (hst : s =ᵐ[volume] t) (w : E → ℝ≥0∞) :
    weightedFiberSum s f w =ᵐ[μHE[finrank ℝ E]] weightedFiberSum t f w := by
  have h₁ := measure_eq_zero_iff_ae_notMem.mp
    (area_image_null_of_lipschitzOn hL.lipschitzOnWith (ae_eq_set.mp hst).1)
  have h₂ := measure_eq_zero_iff_ae_notMem.mp
    (area_image_null_of_lipschitzOn hL.lipschitzOnWith (ae_eq_set.mp hst).2)
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  apply weightedFiberSum_congr_fiber
  intro x
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨by_contra fun hn ↦ hy₁ ⟨x, ⟨hx, hn⟩, hxy⟩, hxy⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨by_contra fun hn ↦ hy₂ ⟨x, ⟨hx, hn⟩, hxy⟩, hxy⟩

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem weightedFiberSum_ae_eq_of_weight_ae {f : E → F} {K : ℝ≥0}
    (hL : LipschitzWith K f) {s : Set E} (hs : NullMeasurableSet s volume)
    {w v : E → ℝ≥0∞} (hwv : w =ᵐ[volume.restrict s] v) :
    weightedFiberSum s f w =ᵐ[μHE[finrank ℝ E]] weightedFiberSum s f v := by
  have hz : volume ({x | w x ≠ v x} ∩ s) = 0 := by
    rw [← Measure.restrict_apply₀' hs]
    exact ae_iff.mp hwv
  have him := measure_eq_zero_iff_ae_notMem.mp
    (area_image_null_of_lipschitzOn hL.lipschitzOnWith hz)
  filter_upwards [him] with y hy
  unfold weightedFiberSum
  apply tsum_congr
  intro x
  by_contra hne
  exact hy ⟨x.1, ⟨hne, x.2.1⟩, x.2.2⟩

theorem weighted_area_formula_lipschitz_fiber_sum_nullMeasurable
    {f : E → F} {K : ℝ≥0} (hL : LipschitzWith K f)
    {s : Set E} (hs : NullMeasurableSet s volume)
    {w : E → ℝ≥0∞} (hw : AEMeasurable w (volume.restrict s)) :
    (∫⁻ y, weightedFiberSum s f w y ∂μHE[finrank ℝ E]) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) * w x ∂volume := by
  obtain ⟨t, hts, ht, htae⟩ := hs.exists_measurable_subset_ae_eq
  calc
    _ = ∫⁻ y, weightedFiberSum s f (hw.mk w) y ∂μHE[finrank ℝ E] :=
      lintegral_congr_ae (weightedFiberSum_ae_eq_of_weight_ae hL hs hw.ae_eq_mk)
    _ = ∫⁻ y, weightedFiberSum t f (hw.mk w) y ∂μHE[finrank ℝ E] :=
      lintegral_congr_ae (weightedFiberSum_ae_eq_of_set_ae hL htae.symm _)
    _ = ∫⁻ x in t, ENNReal.ofReal (areaJacobian f x) * hw.mk w x ∂volume :=
      weighted_area_formula_lipschitz_fiber_sum hL ht hw.measurable_mk
    _ = ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) * hw.mk w x ∂volume :=
      setLIntegral_congr htae
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hw.ae_eq_mk] with x hx
      rw [hx]

theorem aemeasurable_weightedFiberSum_lipschitz_nullMeasurable
    {f : E → F} {K : ℝ≥0} (hL : LipschitzWith K f)
    {s : Set E} (hs : NullMeasurableSet s volume)
    {w : E → ℝ≥0∞} (hw : AEMeasurable w (volume.restrict s)) :
    AEMeasurable (weightedFiberSum s f w) μHE[finrank ℝ E] := by
  obtain ⟨t, _, ht, htae⟩ := hs.exists_measurable_subset_ae_eq
  have hm := aemeasurable_weightedFiberSum_lipschitz hL ht hw.measurable_mk
  exact hm.congr ((weightedFiberSum_ae_eq_of_weight_ae hL hs hw.ae_eq_mk).trans
    (weightedFiberSum_ae_eq_of_set_ae hL htae.symm _)).symm

theorem injective_area_formula_lipschitz_nullMeasurable
    {f : E → F} {K : ℝ≥0} (hL : LipschitzWith K f)
    {s : Set E} (hs : NullMeasurableSet s volume) (hi : InjOn f s) :
    μHE[finrank ℝ E] (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) ∂volume := by
  obtain ⟨t, hts, ht, htae⟩ := hs.exists_measurable_subset_ae_eq
  calc
    _ = μHE[finrank ℝ E] (f '' t) :=
      measure_congr (area_image_ae_eq_of_source_ae hL htae.symm)
    _ = ∫⁻ x in t, ENNReal.ofReal (areaJacobian f x) ∂volume :=
      injective_area_formula_lipschitz hL ht (hi.mono hts)
    _ = _ := setLIntegral_congr htae

end

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
