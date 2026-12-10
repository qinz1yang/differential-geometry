module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.TerminalRigidity
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderModelEvolution
public import DifferentialGeometry.Topology.Covering.CylindricalModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ShrinkingCylinder
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow

open Set
open DifferentialGeometry.Geometry.Metric.Product
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

theorem metric_eq_scalarOneShrinkingCylinderMetric_of_terminal_roundCylinderMetric
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := SpatialNeckCylinderModel) (M := SpatialNeckCylinder))
    (hS : IsSolutionOn S D) {a : ℝ} (ha : a < 0)
    (hcar : Icc a 0 ⊆ D.carrier) (hreg : Ioo a 0 ⊆ D.regular)
    (hR : ∀ t ∈ Icc a 0, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a 0, ∀ x,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K)
    (hzero : S.metric 0 = Geometry.Metric.roundCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) :
    ∀ t, ∀ ht : t ∈ Icc a 0, S.metric t =
      Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.2.trans_lt zero_lt_one) := by
  let _ : SimplyConnectedSpace SpatialNeckCylinder :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphereTwo_prod_real
  have hcomplete : RiemannianMetricComplete (S.metric 0) := by
    rw [hzero, ← DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_eq_roundCylinderMetric,
      DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_eq_roundThreeCylinderShrinkerMetric]
    exact roundThreeCylinderShrinkerMetric_complete
  let x₀ : SpatialNeckCylinder := Classical.choice inferInstance
  have hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.metric 0) x₀
      (metricAlgebraicCurvatureTensorAt (S.metric 0) x₀)) = 1 := by
    rw [hzero]
    exact Curvature.curvatureOperatorImageAt_finrank_roundCylinder x₀
  have hscalar (x : SpatialNeckCylinder) : S.scalar 0 x = 1 := by
    change metricScalarAt (S.metric 0) x = 1
    rw [hzero, metricScalarAt_roundCylinder]
    norm_num
  have haffine := metric_inner_eq_affine_ricci_of_terminal_rank_one_and_scalar_constant_of_simplyConnected
    S hS (by simp [Module.finrank_prod]) ha hcar hreg hR
    hcomplete hbound x₀ hrank hscalar
  intro t ht
  apply DifferentialGeometry.Geometry.Metric.Cylinder.eq_shrinkingCylinderMetric_of_inner_eq_sub_two_mul_ricci_of_roundCylinderMetric
  intro x v w
  have hh := haffine t ht x v w
  rw [hzero] at hh
  convert hh using 1
  ring

theorem metric_eq_shrinkingCylinderMetric_of_terminal_roundCylinderMetric
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := SpatialNeckCylinderModel) (M := SpatialNeckCylinder))
    (hS : IsSolutionOn S D) {a : ℝ} (ha : a < 0)
    (hcar : Icc a 0 ⊆ D.carrier) (hreg : Ioo a 0 ⊆ D.regular)
    (hR : ∀ t ∈ Icc a 0, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a 0, ∀ x,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K)
    (hzero : S.metric 0 = Geometry.Metric.roundCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) :
    ∀ t ∈ Icc a 0, S.metric t =
      DifferentialGeometry.RicciFlow.shrinkingCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) t := by
  intro t ht
  rw [metric_eq_scalarOneShrinkingCylinderMetric_of_terminal_roundCylinderMetric
    S hS ha hcar hreg hR hbound hzero t ht]
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y,z⟩ ⟨v,c⟩ ⟨w,d⟩
  erw [Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner,
    DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_inner
      (ht.2.trans_lt zero_lt_one)]

end DifferentialGeometry.RicciFlow
