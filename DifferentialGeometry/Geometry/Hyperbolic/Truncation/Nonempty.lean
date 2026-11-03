module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.Orientation
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.PeripheralLattice
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.Uniformization

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

theorem nonempty_hyperbolicTruncation :
    ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H) := by
  intro H
  refine exists_truncation_of_peripheral H ?_
  intro Γ _ _ _ hcov e he ξ hξ
  exact peripheral_lattice_of_det_pos Γ hcov
    (fun a δ hδ f hf => det_pos_of_orientation H Γ e he a δ hδ f hf) ξ hξ

end DifferentialGeometry.Geometry.Hyperbolic
