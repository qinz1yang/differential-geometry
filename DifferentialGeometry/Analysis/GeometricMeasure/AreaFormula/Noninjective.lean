/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Branches
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Lipschitz

public section

open Function MeasureTheory Module Set Filter
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

private theorem weighted_area_formula_fiber_sum_regular_injOn
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hr : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hi : InjOn f s) (w : E → ℝ≥0∞) :
    (∫⁻ y, weightedFiberSum s f w y ∂μHE[finrank ℝ E]) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) * w x ∂volume := by
  classical
  have hm : MeasurableSet (f '' s) := hs.image_of_continuousOn_injOn
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) hi
  have hind : (f '' s).indicator (weightedFiberSum s f w) =
      weightedFiberSum s f w := by
    funext y
    by_cases hy : y ∈ f '' s
    · exact indicator_of_mem hy _
    · simp only [indicator_of_notMem hy, weightedFiberSum_eq_zero_of_not_mem_image hy]
  calc
    _ = ∫⁻ y in f '' s, weightedFiberSum s f w y ∂μHE[finrank ℝ E] := by
      rw [← lintegral_indicator hm, hind]
    _ = ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) *
        weightedFiberSum s f w (f x) ∂volume :=
      weighted_area_formula_volume_of_injective_derivative hs hf hr hi _
    _ = _ := setLIntegral_congr_fun hs (fun x hx ↦ by
      rw [weightedFiberSum_eq_of_injOn hi w hx])

theorem measurable_weightedFiberSum_of_regular
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hr : ∀ x ∈ s, Injective (fderiv ℝ f x))
    {w : E → ℝ≥0∞} (hw : Measurable w) : Measurable (weightedFiberSum s f w) := by
  obtain ⟨t, ht, hd, hcover, hi⟩ := exists_injective_partition_of_regularSet hs hf hr
  have hsub (i : ℕ) : t i ⊆ s := hcover ▸ subset_iUnion t i
  have hm (i : ℕ) : Measurable (weightedFiberSum (t i) f w) :=
    measurable_weightedFiberSum_of_injOn (ht i)
      (fun x hx ↦ (hf x (hsub i hx)).continuousAt.continuousWithinAt) (hi i) hw
  have he : weightedFiberSum s f w = fun y ↦ ∑' i, weightedFiberSum (t i) f w y := by
    rw [← hcover]
    funext y
    exact weightedFiberSum_iUnion t hd f w y
  rw [he]
  exact Measurable.tsum hm

theorem weighted_area_formula_fiber_sum_regular
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hr : ∀ x ∈ s, Injective (fderiv ℝ f x))
    {w : E → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y, weightedFiberSum s f w y ∂μHE[finrank ℝ E]) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) * w x ∂volume := by
  obtain ⟨t, ht, hd, hcover, hi⟩ := exists_injective_partition_of_regularSet hs hf hr
  have hsub (i : ℕ) : t i ⊆ s := hcover ▸ subset_iUnion t i
  have hm (i : ℕ) : Measurable (weightedFiberSum (t i) f w) :=
    measurable_weightedFiberSum_of_injOn (ht i)
      (fun x hx ↦ (hf x (hsub i hx)).continuousAt.continuousWithinAt) (hi i) hw
  have he : weightedFiberSum s f w = fun y ↦ ∑' i, weightedFiberSum (t i) f w y := by
    rw [← hcover]
    funext y
    exact weightedFiberSum_iUnion t hd f w y
  rw [he, lintegral_tsum (fun i ↦ (hm i).aemeasurable)]
  conv_rhs => rw [← hcover, lintegral_iUnion ht hd]
  apply tsum_congr
  intro i
  exact weighted_area_formula_fiber_sum_regular_injOn (ht i)
    (fun x hx ↦ hf x (hsub i hx)) (fun x hx ↦ hr x (hsub i hx)) (hi i) w

private theorem weightedFiberSum_ae_eq_regularSet {f : E → F} {K : ℝ≥0}
    (hL : LipschitzWith K f) (s : Set E) (w : E → ℝ≥0∞) :
    weightedFiberSum s f w =ᵐ[μHE[finrank ℝ E]]
      weightedFiberSum (s ∩ regularSet f) f w := by
  have hz : ∀ᵐ y ∂(μHE[finrank ℝ E] : Measure F), y ∉ f '' (s \ regularSet f) :=
    measure_eq_zero_iff_ae_notMem.mp (image_compl_regularSet_eq_zero hL s)
  filter_upwards [hz] with y hy
  apply weightedFiberSum_congr_fiber
  intro x
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨⟨hx, by_contra fun hn ↦ hy ⟨x, ⟨hx, hn⟩, hxy⟩⟩, hxy⟩
  · exact fun hx ↦ ⟨hx.1.1, hx.2⟩

theorem aemeasurable_weightedFiberSum_lipschitz
    {f : E → F} {K : ℝ≥0} (hL : LipschitzWith K f)
    {s : Set E} (hs : MeasurableSet s) {w : E → ℝ≥0∞} (hw : Measurable w) :
    AEMeasurable (weightedFiberSum s f w) μHE[finrank ℝ E] :=
  (measurable_weightedFiberSum_of_regular (hs.inter (measurableSet_regularSet f))
    (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2) hw).aemeasurable.congr
      (weightedFiberSum_ae_eq_regularSet hL s w).symm

theorem weighted_area_formula_lipschitz_fiber_sum
    {f : E → F} {K : ℝ≥0} (hL : LipschitzWith K f)
    {s : Set E} (hs : MeasurableSet s) {w : E → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y, weightedFiberSum s f w y ∂μHE[finrank ℝ E]) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) * w x ∂volume := by
  calc
    _ = ∫⁻ y, weightedFiberSum (s ∩ regularSet f) f w y ∂μHE[finrank ℝ E] :=
      lintegral_congr_ae (weightedFiberSum_ae_eq_regularSet hL s w)
    _ = ∫⁻ x in s ∩ regularSet f, ENNReal.ofReal (areaJacobian f x) * w x ∂volume :=
      weighted_area_formula_fiber_sum_regular (hs.inter (measurableSet_regularSet f))
        (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2) hw
    _ = _ := lintegral_areaJacobian_inter_regularSet hL hs w

theorem area_formula_lipschitz_multiplicity
    {f : E → F} {K : ℝ≥0} (hL : LipschitzWith K f)
    {s : Set E} (hs : MeasurableSet s) :
    (∫⁻ y, multiplicity s f y ∂μHE[finrank ℝ E]) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobian f x) ∂volume := by
  simpa only [weightedFiberSum_one, mul_one] using
    weighted_area_formula_lipschitz_fiber_sum hL hs (w := fun _ ↦ 1) measurable_const

end

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
