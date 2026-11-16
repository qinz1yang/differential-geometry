module

public import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Geometry.Operator.Gradient.PullbackAt
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

@[expose] public section

namespace DifferentialGeometry.Geometry.Operator

open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [T2Space M] in
theorem mfderiv_gradientFun_pullback
    (g : SmoothRiemannianMetric J N) (φ : M → N) (hφ : ContMDiff I J ∞ φ)
    (hinj : ∀ x, Function.Injective (mfderiv I J φ x))
    (f : N → ℝ) (x : M) (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f (φ x))
    (hsurj : Function.Surjective (mfderiv I J φ x)) :
    mfderiv I J φ x (gradientFun (g.pullback φ hφ hinj) (f ∘ φ) x) =
      gradientFun g f (φ x) := by
  exact mfderiv_gradientFun_comp_of_pullback_inner (g.pullback φ hφ hinj) g
    (hφ.mdifferentiableAt (by simp))
    (SmoothRiemannianMetric.pullback_inner g φ hφ hinj x) hsurj hf

omit [T2Space M] in
theorem normGradSqFun_pullback
    (g : SmoothRiemannianMetric J N) (φ : M → N) (hφ : ContMDiff I J ∞ φ)
    (hinj : ∀ x, Function.Injective (mfderiv I J φ x))
    (f : N → ℝ) (x : M) (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f (φ x))
    (hsurj : Function.Surjective (mfderiv I J φ x)) :
    normGradSqFun (g.pullback φ hφ hinj) (f ∘ φ) x = normGradSqFun g f (φ x) := by
  exact normGradSqFun_comp_of_pullback_inner (g.pullback φ hφ hinj) g
    (hφ.mdifferentiableAt (by simp))
    (SmoothRiemannianMetric.pullback_inner g φ hφ hinj x) hsurj hf

end

end DifferentialGeometry.Geometry.Operator
