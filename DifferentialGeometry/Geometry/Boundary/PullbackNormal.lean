module

public import DifferentialGeometry.Geometry.Boundary.DefiningFunction.Basic
public import DifferentialGeometry.Geometry.Operator.GradientPullback

public section

namespace DifferentialGeometry.Geometry.Boundary

open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [T2Space M] in
theorem mfderiv_levelSetOutwardNormal_pullback
    (g : SmoothRiemannianMetric J N) (φ : M → N) (hφ : ContMDiff I J ∞ φ)
    (hinj : ∀ x, Function.Injective (mfderiv I J φ x))
    (f : N → ℝ) (x : M) (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f (φ x))
    (hsurj : Function.Surjective (mfderiv I J φ x)) :
    mfderiv I J φ x (Boundary.levelSetOutwardNormal (g.pullback φ hφ hinj) (f ∘ φ) x) =
      Boundary.levelSetOutwardNormal g f (φ x) := by
  have hnorm := Operator.normGradSqFun_pullback g φ hφ hinj f x hf hsurj
  change (g.pullback φ hφ hinj).inner x
    (Operator.gradientFun (g.pullback φ hφ hinj) (f ∘ φ) x)
    (Operator.gradientFun (g.pullback φ hφ hinj) (f ∘ φ) x) =
    g.inner (φ x) (Operator.gradientFun g f (φ x)) (Operator.gradientFun g f (φ x)) at hnorm
  unfold Boundary.levelSetOutwardNormal
  rw [hnorm]
  split_ifs
  · rw [map_smul, Operator.mfderiv_gradientFun_pullback g φ hφ hinj f x hf hsurj]
  · exact map_zero _

end

end DifferentialGeometry.Geometry.Boundary
