module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.Tactic.Cases
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic

public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem chartInvGram_inverse
    (g : SmoothRiemannianMetric I M) (alpha : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) alpha).baseSet) :
    MetricInverseInBasis (I := I) g x
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) alpha hx)
      (fun i j => chartInvGramMatrix (I := I) g alpha x i j) := by
  classical
  have hgram : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) alpha hx i)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) alpha hx j) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g alpha x i j := by
    intro i j
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply]
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply (I := I) g alpha x i j).symm
  intro i j
  refine ⟨?_, ?_⟩
  · simp only [hgram]
    rw [← Matrix.mul_apply,
      chartInvGramMatrix_mul_chartGramMatrix (I := I) g alpha hx,
      Matrix.one_apply]
  · simp only [hgram]
    rw [← Matrix.mul_apply,
      chartGramMatrix_mul_chartInvGramMatrix (I := I) g alpha hx,
      Matrix.one_apply]

end DifferentialGeometry.Geometry.Connection
