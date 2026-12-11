module

public import DifferentialGeometry.Geometry.Manifold.Diffeomorphism
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Defs

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry Manifold Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

universe u v

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]

omit [FiniteDimensional ℝ F] in
theorem localPullInner_pullbackMetricCross_symm_comp (g : SmoothRiemannianMetric J N)
    (ψ : M ≃ₘ⟮I, J⟯ N) (f : X → N) (x : X) :
    localPullInner (I := I') (J := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ) (ψ.symm ∘ f) x =
      localPullInner (I := I') (J := J) g f x := by
  ext a b
  rw [localPullInner_apply, localPullInner_apply, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    Diffeomorph.mfderiv_comp_symm, Diffeomorph.mfderiv_comp_symm]
  have hx : ψ ((ψ.symm ∘ f) x) = f x := by simp
  rw [hx]

end Generic

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E H₀}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] [T2Space M₀]
  [SigmaCompactSpace M₀]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [SigmaCompactSpace M₀] [T2Space M] [SigmaCompactSpace M] in
theorem paramDensity_pullbackMetricCross (g : SmoothRiemannianMetric I M)
    (ψ : M₀ ≃ₘ⟮I₀, I⟯ M) (f : E → M) :
    paramDensity (I := I₀) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ) (ψ.symm ∘ f) =
      paramDensity (I := I) g f := by
  funext w
  have hG : paramGramMatrix (I := I₀) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ) (ψ.symm ∘ f) w =
      paramGramMatrix (I := I) g f w := by
    ext i j
    have h := congrArg (fun L : TangentSpace 𝓘(ℝ, E) w →L[ℝ] TangentSpace 𝓘(ℝ, E) w →L[ℝ] ℝ =>
      L (Multilinear.Coordinates.chartModelBasis E i) (Multilinear.Coordinates.chartModelBasis E j))
      (localPullInner_pullbackMetricCross_symm_comp (I' := 𝓘(ℝ, E)) g ψ f w)
    rw [paramGramMatrix_apply, paramGramMatrix_apply]
    exact h
  rw [paramDensity_apply, paramDensity_apply, hG]

end Volume

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian
