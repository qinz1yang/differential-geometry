import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.MGLThickC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.MGLVolumeC12X

set_option autoImplicit false

noncomputable section

open DifferentialGeometry
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime.External

universe u

private theorem mglB_ball_one_subset_ball_two (H : FiniteVolumeHyperbolicModel.{u})
    {p y : H.Carrier} (hy : y ∈ riemannianBallOf H.metric p 1) :
    riemannianBallOf H.metric p 1 ⊆ riemannianBallOf H.metric y 2 := by
  intro z hz
  have hyp : riemannianEDistOf H.metric y p < ENNReal.ofReal 1 := by
    rw [riemannianEDistOf_comm]
    exact hy
  have hpz : riemannianEDistOf H.metric p z < ENNReal.ofReal 1 := hz
  change riemannianEDistOf H.metric y z < ENNReal.ofReal 2
  calc riemannianEDistOf H.metric y z
      ≤ riemannianEDistOf H.metric y p + riemannianEDistOf H.metric p z :=
        riemannianEDistOf_triangle _ _ _ _
    _ < ENNReal.ofReal 1 + ENNReal.ofReal 1 := ENNReal.add_lt_add hyp hpz
    _ = ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_add zero_le_one zero_le_one]
      norm_num

theorem exists_thick_ball_volume_lower_C12X :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ H : FiniteVolumeHyperbolicModel.{u}, ∃ x : H.Carrier,
      ∀ y ∈ riemannianBallOf H.metric x a, ENNReal.ofReal c ≤ ballVolume H.metric y 2 := by
  obtain ⟨ε, hε, hA⟩ := exists_thick_uniformization_C12X.{u}
  obtain ⟨c, hc, hB⟩ := exists_ballVolume_lower_of_thick_C12X.{u} hε
  refine ⟨1, c, one_pos, hc, fun H => ?_⟩
  obtain ⟨Γ, _, _, e, he, hmetric, x, hx⟩ := hA H
  refine ⟨e (Quotient.mk _ x), fun y hy => (hB H Γ e he hmetric x hx).trans ?_⟩
  exact MeasureTheory.measure_mono (mglB_ball_one_subset_ball_two H hy)

end DifferentialGeometry.RicciFlow.LongTime.External
