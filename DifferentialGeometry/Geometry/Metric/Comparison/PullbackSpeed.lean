import DifferentialGeometry.Geometry.Metric.Pullback.DerivativeNorm
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set TopologicalSpace
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

noncomputable def pullbackError (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (x : M) : ℝ :=
  tensor0SFiberNorm g x 2 (rawPullbackError h g f x)

theorem metric_le_two_mul_pullback_of_pullbackError_lt (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → N) (U : Opens M)
    (_hf : ContMDiffOn I J ∞ f U) (_hinj : ∀ x ∈ U, Function.Injective (mfderiv I J f x))
    (herr : ∀ x ∈ U, pullbackError g h f x < 1 / 8) :
    ∀ x ∈ U, ∀ v : TangentSpace I x,
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ 2 * g.inner x v v ∧
      g.inner x v v ≤ 2 * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) := by
  intro x hx v
  have h0 : ∀ (L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
      (((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm.toContinuousLinearMap.comp L).uncurryLeft :
        Tensor0SSpace 2 I x) ![v, v] = L v v := fun L => rfl
  have hev : rawPullbackError h g f x ![v, v] =
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) - g.inner x v v := by
    rw [rawPullbackError]
    exact (h0 _).trans (by simp only [sub_apply, localPullInner_apply])
  have hn := abs_apply_le_norm0S g x 2 (rawPullbackError h g f x) ![v, v]
  rw [hev, Fin.prod_univ_two] at hn
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hn
  have hpos : 0 ≤ g.inner x v v := metric_inner_self_nonneg g x v
  rw [Real.mul_self_sqrt hpos] at hn
  have habs : |h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) - g.inner x v v| ≤
      (1 / 8) * g.inner x v v := by
    refine hn.trans ?_
    rw [show Real.sqrt (normSq0S (I := I) g x 2 (rawPullbackError h g f x)) =
      pullbackError g h f x from rfl]
    exact mul_le_mul_of_nonneg_right (le_of_lt (herr x hx)) hpos
  have h1 := abs_le.mp habs
  constructor <;> nlinarith [h1.1, h1.2, hpos]

end DifferentialGeometry.Geometry.Metric
