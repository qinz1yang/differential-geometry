import DifferentialGeometry.Geometry.Connection.MetricTrace.NormBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
import DifferentialGeometry.Geometry.Metric.Trace
import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
import DifferentialGeometry.Geometry.Metric.SolutionBasic

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle

open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRm_eq_iterCov
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : Nat) :
    nablaKRm04Field (I := I) S t k =
      iterCov (I := I) (S.base.metric t) 4 (S.base.rm04 t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hleft := nablaKRm04Field_realizes (I := I) S t k
      have hleft' :
          TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (4 + k) (leviCivitaConnectionOfMetric (I := I) (S.base.metric t))
            (iterCov (I := I) (S.base.metric t) 4 (S.base.rm04 t) k)
            (nablaKRm04Field (I := I) S t (k + 1)) := by
        simpa [SolutionOn.family, SolutionFamily.connection, metricCov, ih] using hleft
      exact Tensor0SBundle.totalNabla0SRealizes_unique (I := I) hleft'
        (iterCov_realizes (I := I) (S.base.metric t) (S.base.rm04 t) k)

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricTower_normSq_le
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : Nat) (x : M) :
    normSq0S (I := I) (S.base.metric t) x (2 + k)
        (ricCovTower (I := I) (S.base.metric t) (S.base.metric t) k x) <=
      (Module.finrank Real E : Real) ^ ((2 + k) + 2) *
        normSq0S (I := I) (S.base.metric t) x (4 + k)
          (nablaKRm04Field (I := I) S t k x) := by
  have hbase :
      CovariantDerivative.ricciSection (I := I) (M := M)
          (leviCivitaConnectionOfMetric (I := I) (S.base.metric t))
          (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
            (I := I) (M := M) (S.base.metric t)) =
        metricTraceCovariantFourField (I := I) (M := M) (S.base.metric t) (S.base.rm04 t) := by
    simpa [SolutionFamily.rm04, metricRm04, metricCov] using
      (levi_civita_ricci_section_eq_riemann_trace (I := I) (M := M) (S.base.metric t))
  simpa [ricCovTower, hbase, nablaKRm_eq_iterCov] using
    (iterRic_normSq_le (I := I) (S.base.metric t) (S.base.rm04 t) k x)

end DifferentialGeometry.RicciFlow
