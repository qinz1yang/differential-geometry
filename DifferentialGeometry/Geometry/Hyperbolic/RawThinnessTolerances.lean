module

public import DifferentialGeometry.Geometry.Hyperbolic.RawMetricThinness

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

theorem raw_thinness_tolerances_pos {H : FiniteVolumeHyperbolicModel.{u}}
    (Tr : HyperbolicTruncation H) (o : H.Carrier) : ∃ η δ : ℝ, 0 < η ∧ 0 < δ := by
  obtain ⟨η, hη, δ, hδ, -⟩ :=
    HyperbolicTruncation.exists_volume_superlevel_preimage_subset_ball_of_raw_pullback_derivatives.{
      u, 0, 0, 0} Tr o
  exact ⟨η, δ, hη, hδ⟩

end DifferentialGeometry.Geometry.Hyperbolic
