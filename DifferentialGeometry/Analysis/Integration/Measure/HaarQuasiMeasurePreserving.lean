module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

@[expose] public section

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis.Integration.Measure

theorem volume_preimage_eq_zero_of_contDiffOn_left_inv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {U V : Set E} {phi psi : E → E} (hmaps : Set.MapsTo phi U V)
    (hpsi : ContDiffOn ℝ 1 psi V) (hleft : Set.LeftInvOn psi phi U)
    {s : Set E} (hs : volume s = 0) :
    volume (phi ⁻¹' s ∩ U) = 0 := by
  have hpsi_diff : DifferentiableOn ℝ psi V := hpsi.differentiableOn_one
  have hpsi_diff' : DifferentiableOn ℝ psi (s ∩ V) :=
    hpsi_diff.mono Set.inter_subset_right
  have hsub : volume (s ∩ V) = 0 := measure_mono_null Set.inter_subset_left hs
  have hnull : volume (psi '' (s ∩ V)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume hpsi_diff' hsub
  refine measure_mono_null ?_ hnull
  intro x hx
  exact ⟨phi x, ⟨hx.1, hmaps hx.2⟩, hleft hx.2⟩

theorem quasiMeasurePreserving_of_contDiffOn_bijection {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {U V : Set E} (_hU : IsOpen U) (_hV : IsOpen V)
    {phi psi : E → E} (hphi_m : Measurable phi) (_hphi : ContDiffOn ℝ 1 phi U)
    (hpsi : ContDiffOn ℝ 1 psi V) (hmaps : Set.MapsTo phi U V)
    (hleft : Set.LeftInvOn psi phi U)
    (_hright : Set.RightInvOn psi phi V) :
    Measure.QuasiMeasurePreserving phi (volume.restrict U) (volume.restrict V) := by
  refine ⟨hphi_m, ?_⟩
  refine MeasureTheory.Measure.AbsolutelyContinuous.mk ?_
  intro s hs_meas hs_zero
  rw [MeasureTheory.Measure.map_apply hphi_m hs_meas,
    MeasureTheory.Measure.restrict_apply (hphi_m hs_meas)]
  rw [MeasureTheory.Measure.restrict_apply hs_meas] at hs_zero
  have hpre := volume_preimage_eq_zero_of_contDiffOn_left_inv hmaps hpsi hleft hs_zero
  have hset : phi ⁻¹' s ∩ U = phi ⁻¹' (s ∩ V) ∩ U := by
    ext x
    constructor
    · rintro ⟨hxs, hxU⟩
      exact ⟨⟨hxs, hmaps hxU⟩, hxU⟩
    · rintro ⟨⟨hxs, _⟩, hxU⟩
      exact ⟨hxs, hxU⟩
  rw [hset]
  exact hpre

end DifferentialGeometry.Analysis.Integration.Measure
