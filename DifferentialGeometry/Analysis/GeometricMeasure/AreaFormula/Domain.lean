/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Completion
public import DifferentialGeometry.Topology.MetricSpace.LipschitzExtension

@[expose] public section

open Function MeasureTheory Module Set Filter
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
def areaJacobianWithin (f : E → F) (s : Set E) (x : E) : ℝ :=
  (fderivWithin ℝ f s x).normDet

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem ae_eq_of_hasFDerivWithinAt
    {s : Set E} (hs : MeasurableSet s) {f : E → F}
    {L Q : E → E →L[ℝ] F}
    (hL : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x)
    (hQ : ∀ x ∈ s, HasFDerivWithinAt f (Q x) s x) :
    L =ᵐ[volume.restrict s] Q := by
  have ha : _root_.ApproximatesLinearOn (fun _ : E ↦ (0 : F))
      (0 : E →L[ℝ] F) s 0 := by
    intro x hx y hy
    simp
  have hz := ha.norm_fderiv_sub_le_of_arbitrary_codomain volume hs (fun x ↦ L x - Q x)
    (fun x hx ↦ ((hL x hx).sub (hQ x hx)).congr
      (fun y _ ↦ (sub_self (f y)).symm) (sub_self (f x)).symm)
  filter_upwards [hz] with x hx
  have hn : ‖L x - Q x‖₊ = 0 := le_antisymm (by simpa only [sub_zero] using hx) bot_le
  exact sub_eq_zero.mp (nnnorm_eq_zero.mp hn)

omit [MeasurableSpace F] [BorelSpace F] in
private theorem ae_fderivWithin_eq_of_lipschitz_extension
    {s : Set E} (hs : NullMeasurableSet s volume) {f g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hfg : EqOn f g s) :
    fderivWithin ℝ f s =ᵐ[volume.restrict s] fderiv ℝ g := by
  have hgood : NullMeasurableSet (s ∩ {x | DifferentiableAt ℝ g x}) volume :=
    hs.inter (measurableSet_of_differentiableAt ℝ g).nullMeasurableSet
  obtain ⟨t, hts, ht, htae⟩ := hgood.exists_measurable_subset_ae_eq
  have he : t =ᵐ[volume] s := htae.trans (by
    filter_upwards [hg.ae_differentiableAt (μ := volume)] with x hx
    simp only [mem_inter_iff, mem_ofPred_eq, hx, and_true])
  have hder (x : E) (hx : x ∈ t) :
      HasFDerivWithinAt f (fderiv ℝ g x) s x :=
    (hts hx).2.hasFDerivAt.hasFDerivWithinAt.congr hfg (hfg (hts hx).1)
  have hd₁ (x : E) (hx : x ∈ t) :
      HasFDerivWithinAt f (fderivWithin ℝ f s x) t x :=
    (hder x hx).differentiableWithinAt.hasFDerivWithinAt.mono
      (fun _ hy ↦ (hts hy).1)
  have hd₂ (x : E) (hx : x ∈ t) :
      HasFDerivWithinAt f (fderiv ℝ g x) t x :=
    (hder x hx).mono (fun _ hy ↦ (hts hy).1)
  have h := ae_eq_of_hasFDerivWithinAt ht hd₁ hd₂
  rwa [Measure.restrict_congr_set he] at h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
private theorem weightedFiberSum_congr_map_eqOn {s : Set E} {f g : E → F}
    (hfg : EqOn f g s) (w : E → ℝ≥0∞) (y : F) :
    weightedFiberSum s f w y = weightedFiberSum s g w y := by
  unfold weightedFiberSum fiber
  exact (Equiv.subtypeEquivRight (show ∀ x, (x ∈ s ∧ f x = y) ↔ (x ∈ s ∧ g x = y) by
    intro x
    exact and_congr_right (fun hx ↦ by rw [hfg hx]))).tsum_eq (fun x ↦ w x.1)

theorem weighted_area_formula_lipschitzOn_fiber_sum
    {s : Set E} (hs : NullMeasurableSet s volume)
    {f : E → F} {K : ℝ≥0} (hL : LipschitzOnWith K f s)
    {w : E → ℝ≥0∞} (hw : AEMeasurable w (volume.restrict s)) :
    (∫⁻ y, weightedFiberSum s f w y ∂μHE[finrank ℝ E]) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobianWithin f s x) * w x ∂volume := by
  obtain ⟨g, L, hg, hfg⟩ := hL.exists_lipschitz_extension
  have hder := ae_fderivWithin_eq_of_lipschitz_extension hs hg hfg
  calc
    _ = ∫⁻ y, weightedFiberSum s g w y ∂μHE[finrank ℝ E] :=
      lintegral_congr (weightedFiberSum_congr_map_eqOn hfg w)
    _ = ∫⁻ x in s, ENNReal.ofReal (areaJacobian g x) * w x ∂volume :=
      weighted_area_formula_lipschitz_fiber_sum_nullMeasurable hg hs hw
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hder] with x hx
      simp only [areaJacobianWithin, areaJacobian, hx]

theorem aemeasurable_weightedFiberSum_lipschitzOn
    {s : Set E} (hs : NullMeasurableSet s volume)
    {f : E → F} {K : ℝ≥0} (hL : LipschitzOnWith K f s)
    {w : E → ℝ≥0∞} (hw : AEMeasurable w (volume.restrict s)) :
    AEMeasurable (weightedFiberSum s f w) μHE[finrank ℝ E] := by
  obtain ⟨g, L, hg, hfg⟩ := hL.exists_lipschitz_extension
  have he : weightedFiberSum s f w = weightedFiberSum s g w :=
    funext (weightedFiberSum_congr_map_eqOn hfg w)
  rw [he]
  exact aemeasurable_weightedFiberSum_lipschitz_nullMeasurable hg hs hw

theorem area_formula_lipschitzOn_multiplicity
    {s : Set E} (hs : NullMeasurableSet s volume)
    {f : E → F} {K : ℝ≥0} (hL : LipschitzOnWith K f s) :
    (∫⁻ y, multiplicity s f y ∂μHE[finrank ℝ E]) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobianWithin f s x) ∂volume := by
  simpa only [weightedFiberSum_one, mul_one] using
    weighted_area_formula_lipschitzOn_fiber_sum hs hL (w := fun _ ↦ 1) aemeasurable_const

theorem injective_area_formula_lipschitzOn
    {s : Set E} (hs : NullMeasurableSet s volume)
    {f : E → F} {K : ℝ≥0} (hL : LipschitzOnWith K f s) (hi : InjOn f s) :
    μHE[finrank ℝ E] (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobianWithin f s x) ∂volume := by
  obtain ⟨g, L, hg, hfg⟩ := hL.exists_lipschitz_extension
  have hgi : InjOn g s := fun x hx y hy hxy ↦ hi hx hy (by rwa [hfg hx, hfg hy])
  have him : f '' s = g '' s := hfg.image_eq
  rw [him, injective_area_formula_lipschitz_nullMeasurable hg hs hgi]
  apply lintegral_congr_ae
  filter_upwards [ae_fderivWithin_eq_of_lipschitz_extension hs hg hfg] with x hx
  simp only [areaJacobianWithin, areaJacobian, hx]

theorem weighted_area_formula_lipschitzOn_fiber_sum_hausdorff_weight
    {s : Set E} (hs : NullMeasurableSet s volume)
    {f : E → F} {K : ℝ≥0} (hL : LipschitzOnWith K f s)
    {w : E → ℝ≥0∞}
    (hw : AEMeasurable w
      ((MeasureTheory.normalizedHausdorffMeasureReal (finrank ℝ E : ℝ)
        (Nat.cast_nonneg _) : Measure E).restrict s)) :
    (∫⁻ y, weightedFiberSum s f w y
      ∂MeasureTheory.normalizedHausdorffMeasureReal (finrank ℝ E : ℝ) (Nat.cast_nonneg _)) =
      ∫⁻ x in s, ENNReal.ofReal (areaJacobianWithin f s x) * w x
        ∂MeasureTheory.normalizedHausdorffMeasureReal (finrank ℝ E : ℝ) (Nat.cast_nonneg _) := by
  simp_rw [HausdorffMeasure.normalizedHausdorffMeasureReal_nat_eq_euclideanHausdorffMeasure] at hw ⊢
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at hw ⊢
  exact weighted_area_formula_lipschitzOn_fiber_sum hs hL hw

end

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
