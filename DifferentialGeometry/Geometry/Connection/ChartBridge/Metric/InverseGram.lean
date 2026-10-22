import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Tactic.Cases
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
import DifferentialGeometry.Geometry.Operator.Gradient.Basic

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem chartInvGram_inverse
    (g : SmoothRiemannianMetric I M) (alpha : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) alpha).baseSet) :
    MetricInverseInBasis (I := I) g x
      (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) alpha hx)
      (fun i j => chartInvGramMatrix (I := I) g alpha x i j) := by
  classical
  have hgram : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) alpha hx i)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) alpha hx j) =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g alpha x i j := by
    intro i j
    rw [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
    exact (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply (I := I) g alpha x i j).symm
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
