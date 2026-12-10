module

public import DifferentialGeometry.Geometry.Curvature.Bounds.MixedMetricDerivative
public import DifferentialGeometry.Geometry.Curvature.DifferenceFields
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricDifference

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison

open _root_.Bundle Set DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra (metricDiffSq)
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def metricDifferenceDensity (g h : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  metricDiffSq (I := I) g h x + connectionDifferenceSq (I := I) g h x +
    rmDiffSq (I := I) g h x

theorem metricDifferenceDensity_le_of_curvature_connection_bounds
    (g h : SmoothRiemannianMetric I M) (x : M) {C R₁ R₂ A : ℝ} (hC : 1 ≤ C)
    (heq : ∀ v : TangentSpace I x,
      C⁻¹ * g.inner x v v ≤ h.inner x v v ∧
        h.inner x v v ≤ C * g.inner x v v)
    (hR₁ : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4 (metricRm04At (I := I) g x) ≤ R₁)
    (hR₂ : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) h x 4 (metricRm04At (I := I) h x) ≤ R₂)
    (hA : connectionDifferenceSq (I := I) g h x ≤ A) :
    metricDifferenceDensity (I := I) g h x ≤
      2 * (Module.finrank ℝ E : ℝ) + 2 * C ^ 2 * (Module.finrank ℝ E : ℝ) + A +
        (2 * R₁ + 2 * (Module.finrank ℝ E : ℝ) ^ 7 * C ^ 6 * R₂) := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hself (g : SmoothRiemannianMetric I M) :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 (metricTensorField (I := I) g x) = n := by
    obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
    have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    have hfield : metricTensorField (I := I) g x = metricTensor0S (I := I) g x := by
      ext v
      rw [metricTensorField_apply, metricTensor0S_apply]
    rw [hfield]
    have hcard := normSq0S_metricTensor0S_eq_card (I := I) g basis _ hinv
    rw [Fintype.card_fin,
      show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl] at hcard
    exact hcard
  have hbackground : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
      (metricTensorField (I := I) h x) ≤ C ^ 2 * n := by
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_upper_le_of_equiv (I := I) h g
      x 2 hC (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metric_equiv_symm (I := I) g h x hC heq)
      (metricTensorField (I := I) h x)
    simpa only [hself] using h
  have hmetric : metricDiffSq (I := I) g h x ≤ 2 * n + 2 * C ^ 2 * n := by
    have hsub := _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_sub_le (I := I) g x 2
      (metricTensorField (I := I) g x) (metricTensorField (I := I) h x)
    rw [hself] at hsub
    change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
      (metricTensorField (I := I) g x - metricTensorField (I := I) h x) ≤ _
    nlinarith only [hsub, hbackground]
  have hcross : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4
      (CovariantDerivative.riemannCurvature04At (I := I) g
        (metricCov (I := I) h) (metricCov_smooth (I := I) h) x) ≤
      n ^ 7 * C ^ 6 * R₂ :=
    (norm_sq_cross_curvature_le (I := I) g h x hC heq).trans
      (mul_le_mul_of_nonneg_left hR₂ (by positivity))
  have hriemann : rmDiffSq (I := I) g h x ≤
      2 * R₁ + 2 * n ^ 7 * C ^ 6 * R₂ := by
    have hsub := _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_sub_le (I := I) g x 4
      (metricRm04At (I := I) g x)
      (CovariantDerivative.riemannCurvature04At (I := I) g
        (metricCov (I := I) h) (metricCov_smooth (I := I) h) x)
    change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4
      (metricRm04At (I := I) g x -
        CovariantDerivative.riemannCurvature04At (I := I) g
          (metricCov (I := I) h) (metricCov_smooth (I := I) h) x) ≤ _
    nlinarith only [hsub, hR₁, hcross]
  change metricDiffSq (I := I) g h x + connectionDifferenceSq (I := I) g h x +
    rmDiffSq (I := I) g h x ≤ _
  exact add_le_add (add_le_add hmetric hA) hriemann

end DifferentialGeometry.Geometry.Comparison
