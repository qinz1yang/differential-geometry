module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessTransport
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.MetricConstant

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Neck.MetricComparisonOn

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff

universe u

variable {M N : Type u}
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]

def ofMapMetricApproximation
    {K : Set N} {eps : ℝ} {order : ℕ} {F : N → M}
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    (D : Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.MapMetricApproximationOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) K eps order F g h) (times : Set ℝ) :
    MetricComparisonOn (fun _ => g) (fun _ => h) F K times order eps := by
  let A := D.pullback - metricTensorField g
  have hbound (a : ℕ) (ha : a ≤ order) (y : N) (hy : y ∈ K) :
      tensor02CovDerivNormWith a A g g y ≤ eps := by
    cases a with
    | zero =>
        change DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm D.pullback g y ≤ eps
        exact D.c0_small y hy
    | succ a =>
        unfold tensor02CovDerivNormWith
        dsimp only [A]
        rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDeriv_sub_metricTensorField]
        exact D.cov_deriv_small (a + 1) (by omega) ha y hy
  refine {
    pullback := fun _ => D.pullback
    pullback_eq := fun _ => D.pullback_apply
    jet := fun b _ => if b = 0 then A else 0
    jet_zero := ?_
    jet_succ := ?_
    equivalence := ?_
    close := ?_ }
  · intro s y v
    change D.pullback y v - metricTensorField g y v = _
    rw [metricTensorField_apply]
  · intro b s _hs y _hy v
    simp only [ite_eq_right (Nat.add_one_ne_zero b)]
    change 0 = derivWithin (fun _ => (if b = 0 then A else 0) y v) times s
    simp only [derivWithin_fun_const, Pi.zero_apply]
  · intro s _hs y hy v
    exact DifferentialGeometry.Geometry.Metric.Convergence.tensor_apply_bounds_of_metricTensorErrorNorm_le D.pullback g (D.c0_small y hy) v
  · intro a b hab s _hs y hy
    by_cases hb : b = 0
    · simpa only [ite_eq_left hb] using hbound a (by omega) y hy
    · rw [ite_eq_right hb, tensor02CovDerivNormWith,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
      simpa only [ContMDiffSection.coe_zero, Pi.zero_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S,
        DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero] using D.eps_pos.le

end DifferentialGeometry.Geometry.Neck.MetricComparisonOn
