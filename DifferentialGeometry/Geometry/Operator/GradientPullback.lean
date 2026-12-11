module

public import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Geometry.Operator.Gradient.PullbackAt
public import DifferentialGeometry.Geometry.Operator.Scalar.Defs

public section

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

theorem gradientFun_pullback_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) (f : N → ℝ) (y : M)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (Φ y)) :
    gradientFun (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) (f ∘ (Φ : M → N)) y
      = (Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y).symm
          (gradientFun (I := I) g f (Φ y)) := by
  let _ := (inferInstance : (SigmaCompactSpace M))
  have he : mfderiv I I (Φ : M → N) y
      = ((Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y :
          TangentSpace I y →L[ℝ] TangentSpace I (Φ y))) :=
    (Φ.mfderivToContinuousLinearEquiv_coe (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (x := y)).symm
  apply (metricFlatEquiv (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) y).injective
  ext w
  rw [metricFlatEquiv_apply, metricFlatEquiv_apply, gradientFun_eq, DifferentialGeometry.Geometry.Metric.inner_metricSharp,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, he, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, gradientFun_eq, DifferentialGeometry.Geometry.Metric.inner_metricSharp]
  change mvfderiv (I := I) (f ∘ (Φ : M → N)) y w =
    mvfderiv (I := I) f (Φ y)
      ((Φ.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y) w)
  rw [mvfderiv_comp_apply y hf (Φ.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)) w]
  simp only [he]
  rfl

end

end DifferentialGeometry.Geometry.Operator
