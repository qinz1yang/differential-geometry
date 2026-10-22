import DifferentialGeometry.Geometry.Hyperbolic.Truncation.UniformizationHG03
import DifferentialGeometry.Geometry.Hyperbolic.Truncation.PeripheralLatticeHG03
import DifferentialGeometry.Geometry.Hyperbolic.Truncation.OrientationHG03

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

theorem nonempty_hyperbolicTruncation_HG03 :
    ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H) := by
  intro H
  refine exists_truncation_of_peripheral_HG03 H ?_
  intro Γ _ _ _ hcov e he ξ hξ
  exact peripheral_lattice_of_det_pos_HG03 Γ hcov
    (fun a δ hδ f hf => det_pos_of_orientation_HG03 H Γ e he a δ hδ f hf) ξ hξ

end DifferentialGeometry.Geometry.Hyperbolic
