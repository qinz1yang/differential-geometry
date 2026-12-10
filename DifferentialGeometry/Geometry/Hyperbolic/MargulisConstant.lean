module

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Lattices.Margulis

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Hyperbolic
open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal

theorem exists_margulis_constant_three :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Γ : Subgroup (PO 3 1), IsDiscrete (SetLike.coe Γ) →
      ∀ x : HUpper 3, Group.IsVirtuallyNilpotent (Margulis.smallSubgroup (by norm_num) Γ ε x) :=
  Margulis.exists_margulis_constant (by norm_num)
