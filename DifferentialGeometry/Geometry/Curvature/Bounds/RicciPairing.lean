module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped BigOperators Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [CompleteSpace E]

theorem abs_ricci_pairing_le_of_metric_le
    (g gRef : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) {B C Rv Rw : ℝ} (hB : 0 ≤ B)
    (hmetric : ∀ u : TangentSpace I x, g.inner x u u ≤ B * gRef.inner x u u)
    (hRic : Real.sqrt (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x)) ≤ C)
    (hv : Real.sqrt (gRef.inner x v v) ≤ Rv)
    (hw : Real.sqrt (gRef.inner x w w) ≤ Rw) :
    |metricRicciAt (I := I) g x (vec2 v w)| ≤ C * B * (Rv * Rw) := by
  have hC : 0 ≤ C := (Real.sqrt_nonneg _).trans hRic
  have hRv : 0 ≤ Rv := (Real.sqrt_nonneg _).trans hv
  have hRw : 0 ≤ Rw := (Real.sqrt_nonneg _).trans hw
  have hv' : Real.sqrt (g.inner x v v) ≤ Real.sqrt B * Rv := by
    calc
      _ ≤ Real.sqrt (B * gRef.inner x v v) := Real.sqrt_le_sqrt (hmetric v)
      _ = Real.sqrt B * Real.sqrt (gRef.inner x v v) := Real.sqrt_mul hB _
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg B)
  have hw' : Real.sqrt (g.inner x w w) ≤ Real.sqrt B * Rw := by
    calc
      _ ≤ Real.sqrt (B * gRef.inner x w w) := Real.sqrt_le_sqrt (hmetric w)
      _ = Real.sqrt B * Real.sqrt (gRef.inner x w w) := Real.sqrt_mul hB _
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg B)
  have hprod : Real.sqrt (g.inner x v v) *
      Real.sqrt (g.inner x w w) ≤ B * (Rv * Rw) := by
    calc
      _ ≤ (Real.sqrt B * Rv) * (Real.sqrt B * Rw) :=
        mul_le_mul hv' hw' (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt B) ^ 2 * (Rv * Rw) := by ring
      _ = B * (Rv * Rw) := by rw [Real.sq_sqrt hB]
  have heval := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq_mul_prod (I := I) g x 2 (metricRicciAt (I := I) g x) (vec2 v w)
  have heval' : |metricRicciAt (I := I) g x (vec2 v w)| ≤ C * (B * (Rv * Rw)) := by
    calc
      _ ≤ Real.sqrt (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x)) *
          (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by
        simpa [Fin.prod_univ_two, vec2] using heval
      _ ≤ C * (B * (Rv * Rw)) :=
        mul_le_mul hRic hprod (by positivity) hC
  calc
    |metricRicciAt (I := I) g x (vec2 v w)| ≤ C * (B * (Rv * Rw)) := heval'
    _ = C * B * (Rv * Rw) := by ring

end DifferentialGeometry.Geometry.Curvature
