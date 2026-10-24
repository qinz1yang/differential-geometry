import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.SystemSource
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureReactionPositivity
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureReactionRegularity

noncomputable section

open Bundle Set CovariantDerivative
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

local notation "Q" => fun (x : M) (B : V x →L[ℝ] V x) =>
  (@LinearMap.toContinuousLinearMap ℝ _ (V x) _ _ _ _ _ (V x) _ _ _ _ _ _ _
    (VectorBundle.finiteDimensional ℝ F V x))
    (@curvatureOperatorReactionEndomorphism3 (V x) _ _
      (VectorBundle.finiteDimensional ℝ F V x) (ContinuousLinearMap.toLinearMap B))

end DifferentialGeometry.Analysis.Parabolic
