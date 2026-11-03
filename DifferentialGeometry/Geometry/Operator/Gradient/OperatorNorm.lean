module

public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

@[expose] public section

noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem gradient_normSq_le_iff_mfderiv_le
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) {A : ℝ} (hA : 0 ≤ A) :
    g.inner x (gradientFun g f x) (gradientFun g f x) ≤ A ^ 2 ↔
      ∀ v : TangentSpace I x, |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v)| ≤
        A * Real.sqrt (g.inner x v v) := by
  have hn : 0 ≤ g.inner x (gradientFun g f x) (gradientFun g f x) :=
    metric_inner_self_nonneg g x _
  constructor
  · intro h v
    have hs : Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) ≤ A :=
      (Real.sqrt_le_left hA).mpr h
    change |mvfderiv (I := I) f x v| ≤ _
    rw [← inner_gradientFun]
    exact (SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x _ v).trans
      (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
  · intro h
    have hh := h (gradientFun g f x)
    change |mvfderiv (I := I) f x (gradientFun g f x)| ≤ _ at hh
    rw [← inner_gradientFun, abs_of_nonneg hn] at hh
    have hs := Real.sq_sqrt hn
    nlinarith [Real.sqrt_nonneg (g.inner x (gradientFun g f x) (gradientFun g f x))]

theorem exists_gradient_direction_of_gradient_normSq_eq
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) {A : ℝ} (hA : 0 < A)
    (hcontact : g.inner x (gradientFun g f x) (gradientFun g f x) = A ^ 2) :
    ∃ v : TangentSpace I x, v ≠ 0 ∧
      A * Real.sqrt (g.inner x v v) = |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v)| := by
  refine ⟨gradientFun g f x, ?_, ?_⟩
  · intro hzero
    rw [hzero] at hcontact
    simp only [map_zero] at hcontact
    linarith [sq_pos_of_pos hA]
  · change A * Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) =
      |mvfderiv (I := I) f x (gradientFun g f x)|
    rw [← inner_gradientFun, hcontact, Real.sqrt_sq hA.le, abs_of_nonneg (sq_nonneg A)]
    ring

end DifferentialGeometry.Geometry.Operator
