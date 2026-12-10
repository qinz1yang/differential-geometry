module

public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Metric.TangentNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_cauchy_schwarz_sq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem gradientFun_sq_le_of_metric_le
    (g₀ g₁ : SmoothRiemannianMetric I M) {x : M} {c A : ℝ}
    (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hle : ∀ v : TangentSpace I x, g₀.inner x v v ≤ c * g₁.inner x v v)
    (f : M → ℝ)
    (hgrad : g₀.inner x (gradientFun (I := I) g₀ f x)
      (gradientFun (I := I) g₀ f x) ≤ A) :
    g₁.inner x (gradientFun (I := I) g₁ f x)
      (gradientFun (I := I) g₁ f x) ≤ c * A := by
  set X : TangentSpace I x := gradientFun (I := I) g₁ f x with hX
  set Y : TangentSpace I x := gradientFun (I := I) g₀ f x with hY
  have hz0 : 0 ≤ g₁.inner x X X :=
    metric_inner_self_nonneg (I := I) (M := M) g₁ x X
  have hbnn : 0 ≤ g₀.inner x X X :=
    metric_inner_self_nonneg (I := I) (M := M) g₀ x X
  have hkey : g₁.inner x X X = g₀.inner x Y X := by
    rw [hX, hY, inner_gradientFun (I := I) g₁ f x X,
      inner_gradientFun (I := I) g₀ f x X]
  have hcs : (g₀.inner x Y X) ^ 2 ≤ g₀.inner x Y Y * g₀.inner x X X :=
    metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x Y X
  have h1 : (g₁.inner x X X) ^ 2 ≤ (c * A) * g₁.inner x X X := by
    calc
      (g₁.inner x X X) ^ 2 = (g₀.inner x Y X) ^ 2 := by rw [hkey]
      _ ≤ g₀.inner x Y Y * g₀.inner x X X := hcs
      _ ≤ A * g₀.inner x X X := mul_le_mul_of_nonneg_right hgrad hbnn
      _ ≤ A * (c * g₁.inner x X X) :=
        mul_le_mul_of_nonneg_left (hle X) hA
      _ = (c * A) * g₁.inner x X X := by ring
  rcases eq_or_lt_of_le hz0 with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg hc hA
  · have h2 : g₁.inner x X X * g₁.inner x X X ≤ (c * A) * g₁.inner x X X := by
      rw [← pow_two]
      exact h1
    exact le_of_mul_le_mul_right h2 hpos

theorem abs_mvfderiv_add_inner_le_of_gradFun_close (g : SmoothRiemannianMetric I M) {F η : M → ℝ}
    {y : M} {v : TangentSpace I y} {ε lam : ℝ}
    (hF : Real.sqrt (g.inner y (gradFun g F y + v) (gradFun g F y + v)) < ε)
    (hq : Real.sqrt (g.inner y (gradFun g η y - gradFun g F y) (gradFun g η y - gradFun g F y)) ≤
      lam)
    (w : TangentSpace I y) :
    |mvfderiv I η y w + g.inner y v w| ≤ (ε + lam) * Real.sqrt (g.inner y w w) := by
  have hd : mvfderiv I η y w = g.inner y (gradFun g η y) w :=
    (inner_gradFun g η y w).symm
  have hsplit : mvfderiv I η y w + g.inner y v w =
      g.inner y (gradFun g η y - gradFun g F y) w + g.inner y (gradFun g F y + v) w := by
    rw [hd]
    simp
    ring
  rw [hsplit]
  have h1 := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g y
    (gradFun g η y - gradFun g F y) w
  have h2 := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g y
    (gradFun g F y + v) w
  have hw : 0 ≤ Real.sqrt (g.inner y w w) := Real.sqrt_nonneg _
  have h1' : Real.sqrt (g.inner y (gradFun g η y - gradFun g F y)
      (gradFun g η y - gradFun g F y)) * Real.sqrt (g.inner y w w) ≤
      lam * Real.sqrt (g.inner y w w) := mul_le_mul_of_nonneg_right hq hw
  have h2' : Real.sqrt (g.inner y (gradFun g F y + v) (gradFun g F y + v)) *
      Real.sqrt (g.inner y w w) ≤ ε * Real.sqrt (g.inner y w w) :=
    mul_le_mul_of_nonneg_right hF.le hw
  calc |g.inner y (gradFun g η y - gradFun g F y) w + g.inner y (gradFun g F y + v) w|
      ≤ |g.inner y (gradFun g η y - gradFun g F y) w| + |g.inner y (gradFun g F y + v) w| :=
        abs_add_le _ _
    _ ≤ (ε + lam) * Real.sqrt (g.inner y w w) := by linarith

section MetricNorm

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] in
theorem abs_mvfderiv_le_mul_sqrt_of_unit {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] [RiemannianBundle (fun x : M' => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M')
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    {f : M' → ℝ} {y : M'} {h : ℝ}
    (hunit : ∀ w : TangentSpace I y, g.inner y w w = 1 → |mvfderiv (I := I) f y w| ≤ h)
    (X : TangentSpace I y) :
    |mvfderiv (I := I) f y X| ≤ h * Real.sqrt (g.inner y X X) := by
  have hnorm (Z : TangentSpace I y) : ‖Z‖ = Real.sqrt (g.inner y Z Z) := by
    rw [norm_eq_sqrt_real_inner, hEnorm.inner_eq]
  rw [← hnorm]
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  set w : TangentSpace I y := ‖X‖⁻¹ • X with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hwg : g.inner y w w = 1 := by
    rw [← hEnorm.inner_eq, real_inner_self_eq_norm_sq, hwn, one_pow]
  have hXw : X = ‖X‖ • w := by
    rw [hw, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have h1 := hunit w hwg
  rw [hXw, map_smul, smul_eq_mul, abs_mul, abs_of_pos hpos, norm_smul, norm_norm, hwn,
    mul_one]
  exact mul_le_mul_of_nonneg_left h1 hpos.le |>.trans (by rw [mul_comm])

omit [FiniteDimensional ℝ E] in
theorem abs_scaled_mvfderiv_sub_inner_le {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] [RiemannianBundle (fun x : M' => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M')
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    {f : M' → ℝ} {y : M'} {v : TangentSpace I y} {q ι : ℝ} (hq : 0 ≤ q) (hv : g.inner y v v = 1)
    (hpin : ∀ X : TangentSpace I y,
      |mvfderiv (I := I) f y X - g.inner y v X| ≤ ι * Real.sqrt (g.inner y X X))
    (X : TangentSpace I y) :
    |q * mvfderiv (I := I) f y X - g.inner y v X| ≤
      (q * ι + |q - 1|) * Real.sqrt (g.inner y X X) := by
  have hnorm (Z : TangentSpace I y) : ‖Z‖ = Real.sqrt (g.inner y Z Z) := by
    rw [norm_eq_sqrt_real_inner, hEnorm.inner_eq]
  have h1 := hpin X
  have h2 : |g.inner y v X| ≤ Real.sqrt (g.inner y X X) := by
    have h := abs_real_inner_le_norm v X
    rwa [hEnorm.inner_eq, hnorm, hnorm, hv, Real.sqrt_one, one_mul] at h
  have he : q * mvfderiv (I := I) f y X - g.inner y v X =
      q * (mvfderiv (I := I) f y X - g.inner y v X) + (q - 1) * g.inner y v X := by ring
  rw [he]
  calc |q * (mvfderiv (I := I) f y X - g.inner y v X) + (q - 1) * g.inner y v X|
      ≤ |q * (mvfderiv (I := I) f y X - g.inner y v X)| + |(q - 1) * g.inner y v X| :=
        abs_add_le _ _
    _ ≤ q * (ι * Real.sqrt (g.inner y X X)) + |q - 1| * Real.sqrt (g.inner y X X) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hq)
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (q * ι + |q - 1|) * Real.sqrt (g.inner y X X) := by ring

end MetricNorm

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem abs_mul_mvfderiv_sub_inner_le_of_gradFun
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) {φ : M → ℝ} {y : M}
    {v : TangentSpace I y} {q c : ℝ}
    (h : Real.sqrt (g.inner y (q • gradFun g φ y - v) (q • gradFun g φ y - v)) ≤ c)
    (X : TangentSpace I y) :
    |q * mvfderiv I φ y X - g.inner y v X| ≤ c * Real.sqrt (g.inner y X X) := by
  have hg := inner_gradFun g φ y X
  change g.inner y (gradFun g φ y) X = mvfderiv I φ y X at hg
  have he : q * mvfderiv I φ y X - g.inner y v X = inner ℝ (q • gradFun g φ y - v) X := by
    rw [inner_sub_left, real_inner_smul_left, hEnorm.inner_eq, hEnorm.inner_eq, hg]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [DifferentialGeometry.Geometry.Metric.norm_tangent_eq_sqrt_gInner hEnorm,
    DifferentialGeometry.Geometry.Metric.norm_tangent_eq_sqrt_gInner hEnorm]
  exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

end DifferentialGeometry.Geometry.Operator
