import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureReactionAlgebra
import DifferentialGeometry.Analysis.Matrix.ThreeByThreeReaction

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open scoped BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem curvatureOperatorReactionEndomorphism3_isPositive
    {A : V →ₗ[ℝ] V} (hA : A.IsPositive) :
    (curvatureOperatorReactionEndomorphism3 A).IsPositive := by
  change ((2 : ℝ) • (A.comp A) - (LinearMap.trace ℝ V A) • A +
    (((LinearMap.trace ℝ V A) ^ 2 - LinearMap.trace ℝ V (A.comp A)) / 2) •
      LinearMap.id).IsPositive
  exact LinearMap.reactionPolynomial_posSemidef hA

theorem curvatureOperatorReactionEndomorphism3_inner_nonneg
    {A : V →ₗ[ℝ] V} (hA : A.IsPositive) (v : V) :
    0 ≤ inner ℝ (curvatureOperatorReactionEndomorphism3 A v) v := by
  exact (curvatureOperatorReactionEndomorphism3_isPositive hA).inner_nonneg_left v

end DifferentialGeometry.Geometry.Curvature.DimensionThree
