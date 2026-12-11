module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullback
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem localPullback_curvature_derivative_normSq
    (S : SolutionFamily (I := I) (M := N)) (p : M → N)
    (hp : IsLocalDiffeomorph I I ∞ p) (t : ℝ) (k : ℕ) (x : M) :
    normSq0S ((S.localPullback p hp).metric t) x (4 + k)
      (iterCov ((S.localPullback p hp).metric t) 4
        (metricRm04 ((S.localPullback p hp).metric t)) k x) =
    normSq0S (S.metric t) (p x) (4 + k)
      (iterCov (S.metric t) 4 (metricRm04 (S.metric t)) k (p x)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact Naturality.Pullback.normSq0S_iterCov_localPullMetric (S.metric t) p hp
    (metricRm04 (localPullMetric (S.metric t) p hp)) (metricRm04 (S.metric t))
    (fun y v => metricRm04StandardAt_localPullMetric (S.metric t) p hp
      y (v 0) (v 1) (v 2) (v 3)) k x

variable [I.Boundaryless]

theorem localPullback_ricci_derivative_normSq
    (S : SolutionFamily (I := I) (M := N)) (p : M → N)
    (hp : IsLocalDiffeomorph I I ∞ p) (t : ℝ) (k : ℕ) (x : M) :
    normSq0S ((S.localPullback p hp).metric t) x (2 + k)
      (Bounds.ricCovTower ((S.localPullback p hp).metric t)
        ((S.localPullback p hp).metric t) k x) =
    normSq0S (S.metric t) (p x) (2 + k)
      (Bounds.ricCovTower (S.metric t) (S.metric t) k (p x)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact Naturality.Pullback.normSq0S_iterCov_localPullMetric (S.metric t) p hp
    (metricRicci (localPullMetric (S.metric t) p hp)) (metricRicci (S.metric t))
    (fun y v => Naturality.Pullback.metricRicciAt_localPullMetric (S.metric t) p hp y v) k x

theorem movingShiBoundOn_localPullback
    (S : SolutionFamily (I := I) (M := N)) (p : M → N)
    (hp : IsLocalDiffeomorph I I ∞ p) {U : Set N} {V : Set M}
    {a b K : ℝ} {k : ℕ} (hmap : MapsTo p V U)
    (hbound : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn U a b (fun _ t => S.metric t) k K) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn V a b (fun _ t => (S.localPullback p hp).metric t) k K := by
  intro j hj i t ht x hx
  rw [S.localPullback_ricci_derivative_normSq p hp t j x]
  exact hbound j hj i t ht (p x) (hmap hx)

end DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
