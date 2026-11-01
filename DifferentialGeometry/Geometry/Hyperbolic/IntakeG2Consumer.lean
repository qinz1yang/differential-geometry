import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Group.WordMetric
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.UniformSpace.Ascoli
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Lattices.Margulis

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Hyperbolic
open DifferentialGeometry.ProjectiveOrthogonalGroup

theorem exists_margulis_constant_three :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Γ : Subgroup (PO 3 1), IsDiscrete (SetLike.coe Γ) →
      ∀ x : HUpper 3, Group.IsVirtuallyNilpotent (Margulis.smallSubgroup (by norm_num) Γ ε x) :=
  Margulis.exists_margulis_constant (by norm_num)
