module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.Defs
public import DifferentialGeometry.Analysis.InnerProductSpace.MetricComparison

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Metric.Perturbation

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma g0FlatCLM_apply (g₀ : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v = dualToCotangent (I := I) (x := x) (g₀.inner x v).toLinearMap := by
  let _ : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  rw [ComparisonEndomorphism.g0FlatCLM, LinearMap.coe_toContinuousLinearMap']; rfl
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma inverseMetricSharpFib_g0FlatCLM_eq_metricSharp (g₀ g' : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    inverseMetricSharpFib (I := I) g' x (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v) =
      DifferentialGeometry.Geometry.Metric.metricSharp
        (I := I) g' x (g₀.inner x v).toLinearMap := by
  rw [inverseMetricSharpFib_apply, g0FlatCLM_apply]
  rw [show cotangentToDualLinear (I := I) (dualToCotangent (I := I) (g₀.inner x v).toLinearMap)
        = (g₀.inner x v).toLinearMap from by
    rw [cotangentToDualLinear_apply, cotangentToDual_dualToCotangent]]
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma cotangentToDual_g0FlatCLM (g₀ : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    cotangentToDual (I := I) (x := x) (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v) w = g₀.inner x v w := by
  rw [g0FlatCLM_apply, cotangentToDual_dualToCotangent]; rfl
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma inverseMetricSharpFib_g0FlatCLM (g₀ : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    inverseMetricSharpFib (I := I) g₀ x (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v) = v := by
  have hkey : (g₀.inner x (inverseMetricSharpFib (I := I) g₀ x (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v)) :
        TangentSpace I x →L[ℝ] ℝ) = g₀.inner x v := by
    ext w
    rw [inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_g0FlatCLM]
  apply TensorInner.Fiber.tangentFlatLinear_injective (I := I) g₀ x
  ext w
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L w) hkey
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma g0FlatCLM_inverseMetricSharpFib
    (g₀ : SmoothRiemannianMetric I M) (x : M) (θ : TensorField.Tensor0SSpace 1 I x) :
    ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₀ x θ) = θ := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
  ext w
  rw [cotangentToDual_g0FlatCLM (I := I) g₀ x
    (inverseMetricSharpFib (I := I) g₀ x θ) w]
  rw [inverseMetricSharpFib_inner (I := I) g₀ x θ w]
  rw [cotangentToDualLinear_apply]
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma metricComparisonDifferenceEndomorphism_toLinearMap_apply
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    ((ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x :
        TangentSpace I x →ₗ[ℝ] TangentSpace I x) v) =
      ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma metricComparisonDifferenceEndomorphism_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v =
      inverseMetricSharpFib (I := I) g₁ x (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v) - v := by
  rw [ComparisonEndomorphism.metricComparisonDifferenceEndomorphism]
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma metricComparisonDifferenceEndomorphism_self (g₀ : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₀ x v = 0 := by
  rw [metricComparisonDifferenceEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM, sub_self]
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma metricComparisonDifferenceEndomorphism_eq_sharp_sub (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v =
      inverseMetricSharpFib (I := I) g₁ x (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v)
        - inverseMetricSharpFib (I := I) g₀ x (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v) := by
  rw [metricComparisonDifferenceEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma inner_g1_metricComparisonDifferenceEndomorphism (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    g₁.inner x (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v) w =
      g₀.inner x v w - g₁.inner x v w := by
  rw [metricComparisonDifferenceEndomorphism_apply, map_sub, sub_apply]
  rw [inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_g0FlatCLM]
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
private lemma g1_self_lower_bound
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) g₀ h δ)
    (x : M) (u : TangentSpace I x) :
    (1 - δ) * g₀.inner x u u ≤ g₁.inner x u u := by
  have hlb := perturbedInner_self_lower_bound (I := I) (M := M) g₀ h hδ x u
  rw [perturbedInner_apply] at hlb
  rw [htie x u u]
  exact hlb
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma sqrt_inner_metricComparisonDifferenceEndomorphism_le
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ) (hδ : metricCauchySchwarzBound (I := I) g₀ h δ)
    (x : M) (v : TangentSpace I x) :
    Real.sqrt (g₀.inner x (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v)
        (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v))
      ≤ (δ / (1 - δ)) * Real.sqrt (g₀.inner x v v) := by
  simpa only [ContinuousLinearMap.toBilinForm_apply,
      metricComparisonDifferenceEndomorphism_toLinearMap_apply] using
    DifferentialGeometry.Analysis.InnerProductSpace.sqrt_metricComparisonDifferenceEndomorphism_le
      (g₀ := (g₀.inner x).toBilinForm)
      (g₁ := (g₁.inner x).toBilinForm)
      (h := (h x).toBilinForm)
      (D := (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x).toLinearMap)
      (by intro a b; exact g₀.symm x a b)
      (by intro a hv; exact g₀.pos x a hv)
      (by intro a b; exact htie x a b)
      (by
        intro a b
        exact inner_g1_metricComparisonDifferenceEndomorphism
          (I := I) g₀ g₁ x a b)
      hδ_lt hδ_nn (by intro a b; exact hδ x a b) v

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma g0_cross_inverseMetricSharp_eq_g1
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x) :
    g₀.inner x (inverseMetricSharpFib (I := I) g₁ x (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x a)) b
      = g₁.inner x (inverseMetricSharpFib (I := I) g₁ x (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x b))
            (inverseMetricSharpFib (I := I) g₁ x (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x a)) := by
  rw [g₀.symm x _ b, ← cotangentToDual_g0FlatCLM (I := I) g₀ x b
    (inverseMetricSharpFib (I := I) g₁ x (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x a)),
    inverseMetricSharpFib_inner, cotangentToDualLinear_apply]
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem metricComparisonDifferenceEndomorphism_g0_self_adjoint (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    g₀.inner x (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v) w
      = g₀.inner x v (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x w) := by
  simpa only [ContinuousLinearMap.toBilinForm_apply,
      metricComparisonDifferenceEndomorphism_toLinearMap_apply] using
    DifferentialGeometry.Analysis.InnerProductSpace.metricComparisonDifferenceEndomorphism_self_adjoint
      (g₀ := (g₀.inner x).toBilinForm)
      (g₁ := (g₁.inner x).toBilinForm)
      (D := (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x).toLinearMap)
      (by intro a b; exact g₀.symm x a b)
      (by intro a b; exact g₁.symm x a b)
      (by
        intro a b
        exact inner_g1_metricComparisonDifferenceEndomorphism
          (I := I) g₀ g₁ x a b)
      v w

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem abs_sum_g0_inner_metricComparisonDifferenceEndomorphism_le
    {n : ℕ} (g₀ g₁ : SmoothRiemannianMetric I M)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ) (hδ : metricCauchySchwarzBound (I := I) g₀ h δ)
    (x : M) (u v : Fin n → TangentSpace I x) :
    |∑ a, g₀.inner x (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x (u a)) (v a)|
      ≤ (δ / (1 - δ)) * Real.sqrt (∑ a, g₀.inner x (u a) (u a))
          * Real.sqrt (∑ a, g₀.inner x (v a) (v a)) := by
  simpa only [ContinuousLinearMap.toBilinForm_apply,
      metricComparisonDifferenceEndomorphism_toLinearMap_apply] using
    DifferentialGeometry.Analysis.InnerProductSpace.abs_sum_metricComparisonDifferenceEndomorphism_le
      (ι := Fin n)
      (g₀ := (g₀.inner x).toBilinForm)
      (g₁ := (g₁.inner x).toBilinForm)
      (h := (h x).toBilinForm)
      (D := (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x).toLinearMap)
      (by intro a b; exact g₀.symm x a b)
      (by intro a hv; exact g₀.pos x a hv)
      (by intro a b; exact htie x a b)
      (by
        intro a b
        exact inner_g1_metricComparisonDifferenceEndomorphism
          (I := I) g₀ g₁ x a b)
      hδ_lt hδ_nn (by intro a b; exact hδ x a b) u v

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem metricComparisonDifferenceEndomorphism_inner_le_sqrt_mul
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ) (hδ : metricCauchySchwarzBound (I := I) g₀ h δ)
    (x : M) (v w : TangentSpace I x) :
    |g₀.inner x (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v) w|
      ≤ (δ / (1 - δ)) * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  simpa only [ContinuousLinearMap.toBilinForm_apply,
      metricComparisonDifferenceEndomorphism_toLinearMap_apply] using
    DifferentialGeometry.Analysis.InnerProductSpace.metricComparisonDifferenceEndomorphism_inner_le
      (g₀ := (g₀.inner x).toBilinForm)
      (g₁ := (g₁.inner x).toBilinForm)
      (h := (h x).toBilinForm)
      (D := (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x).toLinearMap)
      (by intro a b; exact g₀.symm x a b)
      (by intro a hv; exact g₀.pos x a hv)
      (by intro a b; exact htie x a b)
      (by
        intro a b
        exact inner_g1_metricComparisonDifferenceEndomorphism
          (I := I) g₀ g₁ x a b)
      hδ_lt hδ_nn (by intro a b; exact hδ x a b) v w

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem metricComparisonDifferenceEndomorphism_inner_self_le
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ) (hδ : metricCauchySchwarzBound (I := I) g₀ h δ)
    (x : M) (v : TangentSpace I x) :
    g₀.inner x (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v) v
      ≤ (δ / (1 - δ)) * g₀.inner x v v := by
  have hbnd := metricComparisonDifferenceEndomorphism_inner_le_sqrt_mul (I := I) g₀ g₁ h htie hδ_lt hδ_nn hδ x v v
  have hle : g₀.inner x (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v) v
      ≤ (δ / (1 - δ)) * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x v v) :=
    le_trans (le_abs_self _) hbnd
  have hv_nn : 0 ≤ g₀.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g₀ x v
  have hsq : Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x v v) = g₀.inner x v v := by
    rw [← Real.sqrt_mul hv_nn, Real.sqrt_mul_self hv_nn]
  calc g₀.inner x (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v) v
      ≤ (δ / (1 - δ)) * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x v v) := hle
    _ = (δ / (1 - δ)) * (Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x v v)) := by ring
    _ = (δ / (1 - δ)) * g₀.inner x v v := by rw [hsq]
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem abs_inner_metricComparisonDifferenceEndomorphism_le
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ) (hδ : metricCauchySchwarzBound (I := I) g₀ h δ)
    (x : M) (v w : TangentSpace I x) :
    |g₀.inner x (ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v) w|
      ≤ (δ / (1 - δ))
          * (Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w)) := by
  have hbnd := metricComparisonDifferenceEndomorphism_inner_le_sqrt_mul (I := I) g₀ g₁ h htie hδ_lt hδ_nn hδ x v w
  rw [mul_assoc] at hbnd
  exact hbnd

end DifferentialGeometry.Geometry.Metric

end

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
open _root_.Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem metricComparisonEndomorphism_comp_eq_id
    (g h : SmoothRiemannianMetric I M) (x : M) :
    ((inverseMetricSharpFib (I := I) (M := M) g x).comp
        (g0FlatCLM (I := I) (M := M) h x)).comp
      ((inverseMetricSharpFib (I := I) (M := M) h x).comp
        (g0FlatCLM (I := I) (M := M) g x)) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [g0FlatCLM_inverseMetricSharpFib (I := I) h x
    (g0FlatCLM (I := I) g x v)]
  rw [inverseMetricSharpFib_g0FlatCLM (I := I) g x v]

end DifferentialGeometry.Geometry.Metric
