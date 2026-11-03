module

public import DifferentialGeometry.Geometry.Hyperbolic.TruncationStability

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

theorem pair_exists (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) {η : ℝ}
    (hη : 0 < η) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ := by
  obtain ⟨ξ, hξ, n, hn, hr, -⟩ :=
    FiniteVolumeHyperbolicModel.exists_isometry_close_of_truncation_count_le.{u, 0} H o hη
  exact ⟨ξ, hξ, n, hn, hr⟩

end DifferentialGeometry.Geometry.Hyperbolic
