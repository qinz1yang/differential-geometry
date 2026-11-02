import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.GoodFrame
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Recurrence
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Recurrence
import DifferentialGeometry.Geometry.Metric.ReferenceNormComparison

set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem uniform_comparison (k : ℕ) (A D : ℝ) (hA : 1 ≤ A) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R₀ R₁ : SmoothRiemannianMetric I M) {U : Set M}, IsOpen U →
    (∀ x ∈ U, ∀ v : TangentSpace I x,
      A⁻¹ * R₀.inner x v v ≤ R₁.inner x v v ∧ R₁.inner x v v ≤ A * R₀.inner x v v) →
    (∀ j ≤ k, 1 ≤ j → ∀ x ∈ U,
      Real.sqrt (normSq0S R₀ x (2 + j)
        (iterCov R₀ 2 (metricTensorField R₁) j x)) ≤ D) →
    ∀ (T : Tensor0SField (I := I) (M := M) ∞ 2)
      (x : M), x ∈ U → ∀ (ε : ℝ), 0 ≤ ε →
      (∀ j ≤ k, Real.sqrt (normSq0S R₀ x (2 + j) (iterCov R₀ 2 T j x)) ≤ ε) →
      ∀ j ≤ k, Real.sqrt (normSq0S R₁ x (2 + j) (iterCov R₁ 2 T j x)) ≤ C * ε :=
  exists_uniform_tensor_jet_bound (I := I) k A D hA hD

end DifferentialGeometry.Geometry.Metric
