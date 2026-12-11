module

public import DifferentialGeometry.Topology.Manifold.OpenSphereCylinder
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

abbrev SphereCylinder := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ
abbrev SphereCylinderModel := (𝓡 2).prod 𝓘(ℝ)

abbrev CylinderCollar.Coordinates.E3 := EuclideanSpace ℝ (Fin 3)
abbrev CylinderCollar.Coordinates.S2 := Metric.sphere (0 : Coordinates.E3) 1

def cylinderExponentialChart (v : CylinderCollar.Coordinates.S2) : PartialDiffeomorph SphereCylinderModel (𝓡 3) SphereCylinder CylinderCollar.Coordinates.E3 ∞ :=
  (sphereProdRealDiffeomorphPunctured (n := 2) v).toPartialDiffeomorph.trans
    (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3) (puncturedSpace CylinderCollar.Coordinates.E3)
      ⟨⟨v.val, ne_zero_of_mem_unit_sphere v⟩⟩)

end DifferentialGeometry.Topology.Manifold
