module

public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert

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
theorem norm_inverseMetricSharpFib_g0Flat_le
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ) (hδ : metricCauchySchwarzBound (I := I) g₀ h δ)
    (x : M) (v : TangentSpace I x) :
    Real.sqrt (g₀.inner x
        (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v))
        (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v)))
      ≤ (1 / (1 - δ)) * Real.sqrt (g₀.inner x v v) := by
  have hcoeff : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hsplit :
      inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v)
        = DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v + v := by
    rw [DifferentialGeometry.Geometry.Metric.metricComparisonDifferenceEndomorphism_apply, sub_add_cancel]
  rw [hsplit]
  set Dv : TangentSpace I x := DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x v with hDv
  have htri := SmoothRiemannianMetric.gNorm_add_le (I := I) (M := M) g₀ x Dv v
  have hdiff := DifferentialGeometry.Geometry.Metric.sqrt_inner_metricComparisonDifferenceEndomorphism_le (I := I) g₀ g₁ h htie hδ_lt hδ_nn hδ x v
  rw [← hDv] at hdiff
  set Nv : ℝ := Real.sqrt (g₀.inner x v v) with hNv
  have hNv_nn : 0 ≤ Nv := Real.sqrt_nonneg _
  calc Real.sqrt (g₀.inner x (Dv + v) (Dv + v))
      ≤ Real.sqrt (g₀.inner x Dv Dv) + Nv := htri
    _ ≤ (δ / (1 - δ)) * Nv + Nv := _root_.add_le_add hdiff (le_refl Nv)
    _ = (1 / (1 - δ)) * Nv := by
        have hne : (1 - δ) ≠ 0 := ne_of_gt hcoeff
        field_simp
        ring

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert

end
