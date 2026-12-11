module

public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Analysis.Normed.Tensor.Comparison

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem norm_connection_variation_le_of_metric_comparison
    (g₀ g : SmoothRiemannianMetric I M) (y : M)
    (NRy : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 y)
    (Zy a b : TangentSpace I y) {r c : Real}
    (hkos : ∀ v : TangentSpace I y,
      g.inner y Zy v =
        -NRy (vec3 (I := I) a b v) - NRy (vec3 (I := I) b a v)
          + NRy (vec3 (I := I) v a b))
    (hNR : Real.sqrt (normSq0S (I := I) g y 3 NRy) ≤ r)
    (hlow : ∀ v : TangentSpace I y,
      Real.sqrt (g₀.inner y v v) ≤ Real.exp c * Real.sqrt (g.inner y v v))
    (hup : ∀ v : TangentSpace I y,
      Real.sqrt (g.inner y v v) ≤ Real.exp c * Real.sqrt (g₀.inner y v v)) :
    Real.sqrt (g₀.inner y Zy Zy) ≤
      3 * r * Real.exp (3 * c) *
        Real.sqrt (g₀.inner y a a) * Real.sqrt (g₀.inner y b b) := by
  classical
  have hr : 0 ≤ r := (Real.sqrt_nonneg _).trans hNR
  have hR : ∀ p q z : TangentSpace I y,
      |NRy (vec3 (I := I) p q z)| ≤
        r * Real.sqrt (g.inner y p p) * Real.sqrt (g.inner y q q) *
          Real.sqrt (g.inner y z z) := by
    intro p q z
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq_mul_prod (I := I) g y 3 NRy (vec3 (I := I) p q z)
    rw [show (∏ i : Fin 3, Real.sqrt (g.inner y
          (vec3 (I := I) p q z i) (vec3 (I := I) p q z i))) =
        Real.sqrt (g.inner y p p) * Real.sqrt (g.inner y q q) *
          Real.sqrt (g.inner y z z) by
      rw [Fin.prod_univ_three]
      simp [vec3]] at h
    calc |NRy (vec3 (I := I) p q z)| ≤
          Real.sqrt (normSq0S (I := I) g y 3 NRy) *
            (Real.sqrt (g.inner y p p) * Real.sqrt (g.inner y q q) *
              Real.sqrt (g.inner y z z)) := h
      _ ≤ r * (Real.sqrt (g.inner y p p) * Real.sqrt (g.inner y q q) *
              Real.sqrt (g.inner y z z)) :=
          mul_le_mul_of_nonneg_right hNR (by positivity)
      _ = r * Real.sqrt (g.inner y p p) * Real.sqrt (g.inner y q q) *
            Real.sqrt (g.inner y z z) := by ring
  exact DifferentialGeometry.Analysis.Normed.Tensor.connectionVariation_norm_le_of_metric_comparison
    (fun v w => g₀.inner y v w) (fun v w => g.inner y v w)
    (fun p q z => NRy (vec3 (I := I) p q z)) Zy a b hr
    (fun v => DifferentialGeometry.metric_inner_self_nonneg
      (I := I) (M := M) g y v)
    (fun v => hkos v) hR hlow hup

end DifferentialGeometry.Geometry.Connection

end
