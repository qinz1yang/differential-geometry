module

public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeTrace
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantCurvatureFields
public import DifferentialGeometry.Geometry.Metric.Trace
public import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

open DifferentialGeometry.Geometry.Curvature.Bounds
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricTower_normSq_le
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : Nat) (x : M) :
    normSq0S (I := I) (S.metric t) x (2 + k)
        (ricCovTower (I := I) (S.metric t) (S.metric t) k x) <=
      (Module.finrank Real E : Real) ^ ((2 + k) + 2) *
        normSq0S (I := I) (S.metric t) x (4 + k)
          (nablaKRm04Field (I := I) S t k x) := by
  have hbase :
      CovariantDerivative.ricciSection (I := I) (M := M)
          (leviCivitaConnection (I := I) (S.metric t))
          (leviCivitaConnection_contMDiffCovariantDerivativeLocally
            (I := I) (M := M) (S.metric t)) =
        metricTraceCovariantFourField (I := I) (M := M) (S.metric t) (S.rm04 t) := by
    simpa [SolutionBasic.SolutionFamily.rm04, metricRm04, metricCov] using
      (Curvature.Metric.levi_civita_ricci_section_eq_riemann_trace (I := I) (M := M) (S.metric t))
  simpa [ricCovTower, hbase, nablaKRm_eq_iterCov] using
    (iterRic_normSq_le (I := I) (S.metric t) (S.rm04 t) k x)

end DifferentialGeometry.Geometry.Metric.Family
