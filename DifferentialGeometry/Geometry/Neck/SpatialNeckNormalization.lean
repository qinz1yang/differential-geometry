module

public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Neck.SpatialNeck
public import DifferentialGeometry.Geometry.Neck.RecenteringBounds
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

public section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Metric.Product (SpatialNeckCylinder)
open DifferentialGeometry.Geometry.Neck.SpatialNeck (spatialNeckScale)
open DifferentialGeometry.Geometry.Neck (spatialNeckScale_inv_sq)
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

universe u uE uH

theorem two_mul_spatialNeckScale_sq_inv {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    (h : SmoothRiemannianMetric I N) (p : N) (hscalar : 0 < metricScalarAt h p) :
    2 * ((spatialNeckScale h p) ^ 2)⁻¹ = metricScalarAt h p := by
  rw [spatialNeckScale_inv_sq h p hscalar]
  ring

theorem roundCylinderMetric_scalar_eq_one (x : SpatialNeckCylinder) :
    metricScalarAt DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric x = 1 := by
  have h := @DifferentialGeometry.Geometry.Curvature.metricScalarAt_roundCylinder
    (EuclideanSpace ℝ (Fin 3)) _ _ 2 ⟨by simp⟩ x
  rw [DifferentialGeometry.Geometry.Neck.roundCylinderMetric_eq_geometry, h]
  norm_num

theorem two_mul_spatialNeckScale_sq_inv_roundCylinder (x : SpatialNeckCylinder) :
    2 * ((spatialNeckScale
      DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric x) ^ 2)⁻¹ = 1 := by
  rw [two_mul_spatialNeckScale_sq_inv
      DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric x
      (by rw [roundCylinderMetric_scalar_eq_one x]; norm_num),
    roundCylinderMetric_scalar_eq_one x]

end DifferentialGeometry.Geometry.Neck
