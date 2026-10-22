import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Lattices.Margulis
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Lattices.ThickPartCompactness
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Margulis

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Hyperbolic
open DifferentialGeometry.ProjectiveOrthogonalGroup

theorem margulis_constant_three_HGI :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Γ : Subgroup (PO 3 1), IsDiscrete (SetLike.coe Γ) →
      ∀ x : HUpper 3, Group.IsVirtuallyNilpotent (Margulis.smallSubgroup (by norm_num) Γ ε x) :=
  Margulis.exists_margulis_constant (by norm_num)
