import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.NonnegativeCurvatureOperator
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
variable {D : RealTimeInterval}

theorem curvatureOperator_nonnegative_of_initial
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    {T : ℝ} (hT : 0 ≤ T)
    (hslab : Icc 0 T ⊆ D.carrier)
    (hreg : Ioc 0 T ⊆ D.regular)
    (h0 : ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (M := M) (S.base.metric 0) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ t ∈ Icc 0 T, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (M := M) (S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :=
  metric_curvature_operator_nonnegative_preserved (I := I) (S := S)
    (smoothOfSolution S hS) hdim hT hslab hreg h0

end DifferentialGeometry.RicciFlow
