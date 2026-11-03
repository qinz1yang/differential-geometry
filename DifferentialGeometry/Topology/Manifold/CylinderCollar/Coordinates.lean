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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

abbrev SphereCylinder := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ
abbrev SphereCylinderModel := (𝓡 2).prod 𝓘(ℝ)

abbrev Coordinates.E3 := EuclideanSpace ℝ (Fin 3)
abbrev Coordinates.S2 := Metric.sphere (0 : Coordinates.E3) 1
local instance Coordinates.instFactEqNatFinrankRealE3HAddOfNat : Fact (Module.finrank ℝ Coordinates.E3 = 2 + 1) := ⟨by simp⟩

def cylinderExponentialChart (v : Coordinates.S2) : PartialDiffeomorph SphereCylinderModel (𝓡 3) SphereCylinder Coordinates.E3 ∞ :=
  (sphereProdRealDiffeomorphPunctured (n := 2) v).toPartialDiffeomorph.trans
    (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3) (puncturedSpace Coordinates.E3)
      ⟨⟨v.val, ne_zero_of_mem_unit_sphere v⟩⟩)

@[simp] theorem cylinderExponentialChart_apply (v : Coordinates.S2) (q : SphereCylinder) :
    cylinderExponentialChart v q = Real.exp q.2 • (q.1 : Coordinates.E3) := by
  change (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3) (puncturedSpace Coordinates.E3)
      ⟨⟨v.val, ne_zero_of_mem_unit_sphere v⟩⟩)
    ((sphereProdRealDiffeomorphPunctured (n := 2) v) q) = Real.exp q.2 • (q.1 : Coordinates.E3)
  rfl

@[simp] theorem cylinderExponentialChart_source (v : Coordinates.S2) :
    (cylinderExponentialChart v).source = univ := by
  ext q
  change (q ∈ univ ∧ _ ∈ univ) ↔ q ∈ univ
  simp

@[simp] theorem cylinderExponentialChart_target (v : Coordinates.S2) :
    (cylinderExponentialChart v).target = {0}ᶜ := by
  ext x
  change (x ∈ (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3) (puncturedSpace Coordinates.E3)
      ⟨⟨v.val, ne_zero_of_mem_unit_sphere v⟩⟩).target ∧ _ ∈ univ) ↔ x ∈ ({0}ᶜ : Set Coordinates.E3)
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
  simp [puncturedSpace]

theorem cylinderExponentialChart_symm_apply (v : Coordinates.S2) (x : Coordinates.E3) (hx : x ≠ 0) :
    (cylinderExponentialChart v).symm x = (sphereDirection v x, Real.log ‖x‖) := by
  change (sphereProdRealDiffeomorphPunctured (n := 2) v).symm
    ((DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3) (puncturedSpace Coordinates.E3)
      ⟨⟨v.val, ne_zero_of_mem_unit_sphere v⟩⟩).symm x) = _
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply _ _ _ hx]
  rfl

theorem norm_cylinderExponentialChart (v : Coordinates.S2) (q : SphereCylinder) :
    ‖cylinderExponentialChart v q‖ = Real.exp q.2 := by
  rw [cylinderExponentialChart_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_eq_of_mem_sphere, mul_one]

theorem cylinderExponentialChart_zero (v p : Coordinates.S2) :
    cylinderExponentialChart v (p, 0) = p.val := by
  simp

theorem cylinderExponentialChart_symm_sphere (v p : Coordinates.S2) :
    (cylinderExponentialChart v).symm p.val = (p, 0) := by
  rw [← cylinderExponentialChart_zero v p]
  exact (cylinderExponentialChart v).left_inv (by rw [cylinderExponentialChart_source]; trivial)

end DifferentialGeometry.Topology.Manifold
