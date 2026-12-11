module

public import DifferentialGeometry.Geometry.Metric.CovariantTimeDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.CanonicalCurvatureEvolution
import all DifferentialGeometry.Geometry.Metric.CovariantTimeDerivative

public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [BoundarylessManifold I M]

theorem covariantTimeDerivWithin_curvature_canonical_residual {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (k : ℕ) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M) :
    DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin S.metric (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r k x) D.carrier (t : ℝ) =
      metricTraceFirstTwo0STensor (S.metric (t : ℝ))
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) (k + 2) x) + rmResidualField S t k x +
      DifferentialGeometry.Geometry.Metric.ricciTimeCorrection (S.metric (t : ℝ)) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) k x) := by
  have hd := (hasDerivWithinAt_curvature_canonical_residual S hS k t x).derivWithin
    (uniqueDiffWithinAt_of_mem_nhds (D.regular_mem_nhds t.2))
  exact congrArg (fun V : Tensor0SSpace (4 + k) I x =>
    V + DifferentialGeometry.Geometry.Metric.ricciTimeCorrection (S.metric (t : ℝ)) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) k x)) hd
end DifferentialGeometry.RicciFlow
