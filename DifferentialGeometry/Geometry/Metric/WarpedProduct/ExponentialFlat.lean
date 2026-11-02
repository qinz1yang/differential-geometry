import Mathlib.Geometry.Manifold.Immersion
import DifferentialGeometry.Geometry.Curvature.Naturality.FlatCover
import DifferentialGeometry.Geometry.Metric.ProductSlice
import DifferentialGeometry.Geometry.Metric.WarpedProduct.Exponential

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Curvature

variable {E F K M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {I : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold I ∞ M] [T2Space M]

theorem exists_flat_metric_of_exponential_euclidean_cover
    (g : SmoothRiemannianMetric (I.prod (𝓡∂ 1)) (M × EuclideanHalfSpace 1))
    (f : E → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ f)
    (hsurj : Function.Surjective f) (c : ℝ) (hc : 0 < c)
    (hmetric : ∀ (x : E) (r : EuclideanHalfSpace 1)
      (v w : E) (a b : EuclideanSpace ℝ (Fin 1)),
      g.inner (f x, r)
        (mfderiv 𝓘(ℝ, E) I f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v), a)
        (mfderiv 𝓘(ℝ, E) I f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w), b) =
      a 0 * b 0 + Real.exp (-r.val 0) * (c * inner ℝ v w)) :
    ∃ q : SmoothRiemannianMetric I M,
      (∀ (x : M) (v w : TangentSpace I x),
        q.inner x v w = g.inner (x, (⟨0, by simp⟩ : EuclideanHalfSpace 1)) (v, 0) (w, 0)) ∧
      (∀ (x : M) (v w z u : TangentSpace I x),
        metricRm04StandardAt q x v w z u = 0) ∧
      g = q.exponentialWarpedEnd (1 / 2) := by
  let _ : T2Space (EuclideanHalfSpace 1) := by
    unfold EuclideanHalfSpace
    infer_instance
  let q := g.sliceFst (⟨0, by simp⟩ : EuclideanHalfSpace 1)
  have hq : ∀ (x v w : E),
      q.inner (f x)
        (mfderiv 𝓘(ℝ, E) I f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))
        (mfderiv 𝓘(ℝ, E) I f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) =
      c * inner ℝ v w := by
    intro x v w
    rw [SmoothRiemannianMetric.sliceFst_inner, hmetric]
    simp only [PiLp.zero_apply,
      neg_zero, Real.exp_zero, mul_zero, zero_add, one_mul]
  refine ⟨q, ?_, ?_, ?_⟩
  · exact fun x v w => SmoothRiemannianMetric.sliceFst_inner g (⟨0, by simp⟩ : EuclideanHalfSpace 1) x v w
  · exact DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt_eq_zero_of_euclidean_cover
      q f hf hsurj c hc hq
  · apply SmoothRiemannianMetric.ext_inner
    rintro ⟨y, r⟩ v w
    obtain ⟨x, rfl⟩ := hsurj y
    let D := hf.mfderivToContinuousLinearEquiv (by simp) x
    have hD (V : TangentSpace I (f x)) : mfderiv 𝓘(ℝ, E) I f x (D.symm V) = V := by
      rw [← hf.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact D.apply_symm_apply V
    have hm := hmetric x r ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) (D.symm v.1))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) (D.symm w.1)) v.2 w.2
    have hq' := hq x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) (D.symm v.1))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) (D.symm w.1))
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hm hq'
    erw [hD, hD] at hm hq'
    erw [hm, SmoothRiemannianMetric.exponentialWarpedEnd_inner, hq']
    congr 2
    congr 1
    ring


end DifferentialGeometry.Geometry.Metric
