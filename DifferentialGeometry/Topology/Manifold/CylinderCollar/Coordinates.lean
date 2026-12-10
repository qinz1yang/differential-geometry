module

public import DifferentialGeometry.Topology.Manifold.OpenSphereCylinder
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates.Defs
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

public section

noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

@[simp] theorem cylinderExponentialChart_apply (v : CylinderCollar.Coordinates.S2) (q : SphereCylinder) :
    cylinderExponentialChart v q = Real.exp q.2 • (q.1 : CylinderCollar.Coordinates.E3) := by
  change (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3) (puncturedSpace CylinderCollar.Coordinates.E3)
      ⟨⟨v.val, ne_zero_of_mem_unit_sphere v⟩⟩)
    ((sphereProdRealDiffeomorphPunctured (n := 2) v) q) = Real.exp q.2 • (q.1 : CylinderCollar.Coordinates.E3)
  rfl

@[simp] theorem cylinderExponentialChart_source (v : CylinderCollar.Coordinates.S2) :
    (cylinderExponentialChart v).source = univ := by
  ext q
  change (q ∈ univ ∧ _ ∈ univ) ↔ q ∈ univ
  simp

@[simp] theorem cylinderExponentialChart_target (v : CylinderCollar.Coordinates.S2) :
    (cylinderExponentialChart v).target = {0}ᶜ := by
  ext x
  change (x ∈ (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3) (puncturedSpace CylinderCollar.Coordinates.E3)
      ⟨⟨v.val, ne_zero_of_mem_unit_sphere v⟩⟩).target ∧ _ ∈ univ) ↔ x ∈ ({0}ᶜ : Set CylinderCollar.Coordinates.E3)
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
  simp [puncturedSpace]

theorem cylinderExponentialChart_symm_apply (v : CylinderCollar.Coordinates.S2) (x : CylinderCollar.Coordinates.E3) (hx : x ≠ 0) :
    (cylinderExponentialChart v).symm x = (sphereDirection v x, Real.log ‖x‖) := by
  change (sphereProdRealDiffeomorphPunctured (n := 2) v).symm
    ((DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3) (puncturedSpace CylinderCollar.Coordinates.E3)
      ⟨⟨v.val, ne_zero_of_mem_unit_sphere v⟩⟩).symm x) = _
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply _ _ _ hx]
  rfl

theorem norm_cylinderExponentialChart (v : CylinderCollar.Coordinates.S2) (q : SphereCylinder) :
    ‖cylinderExponentialChart v q‖ = Real.exp q.2 := by
  rw [cylinderExponentialChart_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_eq_of_mem_sphere, mul_one]

theorem cylinderExponentialChart_zero (v p : CylinderCollar.Coordinates.S2) :
    cylinderExponentialChart v (p, 0) = p.val := by
  simp

theorem cylinderExponentialChart_symm_sphere (v p : CylinderCollar.Coordinates.S2) :
    (cylinderExponentialChart v).symm p.val = (p, 0) := by
  rw [← cylinderExponentialChart_zero v p]
  exact (cylinderExponentialChart v).left_inv (by rw [cylinderExponentialChart_source]; trivial)

end DifferentialGeometry.Topology.Manifold
