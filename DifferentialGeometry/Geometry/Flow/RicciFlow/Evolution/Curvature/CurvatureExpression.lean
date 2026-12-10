module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.Binary
public import DifferentialGeometry.Geometry.Neck.CurvatureExpression
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection.MetricTrace
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Neck.CurvatureExpression

def baseResidual : CurvatureExpression 4 :=
  .add (.add (.add (.add (.add (.add (.add
    (.smul (-2) (baseTerm btPermE)) (.smul 2 (baseTerm σBt2)))
    (.smul (-2) (baseTerm σBt3))) (.smul 2 (baseTerm σBt4)))
    (baseTerm σD1)) (baseTerm σD2)) (baseTerm σD3)) (baseTerm driftTermFourStarPermutation)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def eval
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) : {s : ℕ} → CurvatureExpression s →
      Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) s
  | _, .curvature k => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t k
  | _, .zero _ => 0
  | _, .add A B => A.eval S t + B.eval S t
  | _, .smul c A => c • A.eval S t
  | _, .product A B => TensorField.Coordinates.tensor0SFieldProduct ∞ (A.eval S t) (B.eval S t)
  | _, .perm e A => Tensor0SField.domDomCongr ∞ e (A.eval S t)
  | _, .trace A => metricTraceFirstTwoField (S.metric t) (A.eval S t)

variable [CompleteSpace E]

theorem eval_spatialDerivative_realizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) {s : ℕ} (A : CurvatureExpression s) :
    TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      s (S.connection t) (A.eval S t) (A.spatialDerivative.eval S t) := by
  induction A with
  | curvature k => exact DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_realizes S t k
  | zero s => exact MetricCompatibility.Tensor.zero_realizes_nabla s (S.connection t)
  | add A B ihA ihB => exact ihA.add ihB
  | smul c A ih => exact ih.smul c
  | product A B ihA ihB =>
      exact TensorNabla.Tensor0S.Algebra.nabla0S_product_realizes (S.connection t) (A.eval S t) (B.eval S t)
        (A.spatialDerivative.eval S t) (B.spatialDerivative.eval S t) ihA ihB
  | perm e A ih =>
      exact TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr (S.connection t) e
        (A.eval S t) (A.spatialDerivative.eval S t) ih
  | trace A ih =>
      have hmc : IsMetricCompatible (S.connection t) (S.metric t) := by
        simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
          leviCivitaConnection_isMetricCompatible (S.metric t)
      exact nablaRealizes_metricTraceFirstTwo (S.connection t) (S.metric t) hmc
        (A.eval S t) (A.spatialDerivative.eval S t) ih

theorem eval_spatialDerivative
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) {k : ℕ} (A : CurvatureExpression (4 + k)) :
    A.spatialDerivative.eval S t = stNabla S t (A.eval S t) :=
  TensorNabla.Naturality.totalNabla0SRealizes_unique (A.eval_spatialDerivative_realizes S t) (stNabla_realizes S t _)

theorem eval_baseResidual
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) :
    CurvatureExpression.baseResidual.eval S t = e0Field S t := by
  rfl
end DifferentialGeometry.Geometry.Neck.CurvatureExpression
