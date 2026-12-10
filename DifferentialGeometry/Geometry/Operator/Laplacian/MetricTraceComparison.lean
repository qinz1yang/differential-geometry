/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Analysis.InnerProductSpace.MetricTraceComparison

public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Operator

noncomputable section

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Curvature (vec2) in
theorem abs_metricTracePair0SAt_le_of_metric_le
    (g h : SmoothRiemannianMetric I M) (x : M) {C : ℝ}
    (hmetric : ∀ v : TangentSpace I x, h.inner x v v ≤ C * g.inner x v v)
    (T : TensorField.Tensor0SSpace (I := I) 2 x) :
    |metricTracePair0SAt g T| ≤
      (Module.finrank ℝ E : ℝ) * C * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S h x 2 T) := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  have htrace : metricTracePair0SAt g T =
      ∑ i, T (vec2 (basis i) (basis i)) := by
    rw [metricTracePair0SAt_eq_sum_basis g basis _ (metricInverseInBasis_of_orthonormal g basis hON)]
    simp [identityInvMetric, diagonalInvMetric]
  have htrace' : metricTracePair0SAt g T =
      ∑ i, T (fun _ => basis i) := by
    rw [htrace]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext a
    fin_cases a <;> simp [vec2]
  rw [htrace']
  have hmain :=
    DifferentialGeometry.Analysis.InnerProductSpace.abs_metricTrace_le_of_inner_le
      (fun v w => g.inner x v w) (fun v w => h.inner x v w) basis
      (fun v => metric_inner_self_nonneg (I := I) (M := M) h x v)
      (fun v => hmetric v)
      (fun i j => hON i j)
      (fun v => T v)
      (fun v => abs_apply_le_sqrt_normSq_mul_prod (I := I) h x 2 T v)
  have hfr : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  simpa only [Fintype.card_fin, hfr] using hmain
theorem abs_metricTracePair0SAt_le_of_metric_lower_bound
    (g h : SmoothRiemannianMetric I M) (x : M) {c : ℝ} (hc : 0 < c)
    (hmetric : ∀ v : TangentSpace I x, c * h.inner x v v ≤ g.inner x v v)
    (T : TensorField.Tensor0SSpace (I := I) 2 x) :
    |metricTracePair0SAt g T| ≤
      (Module.finrank ℝ E : ℝ) / c * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S h x 2 T) := by
  have hm (v : TangentSpace I x) : h.inner x v v ≤ c⁻¹ * g.inner x v v := by
    have hh := mul_le_mul_of_nonneg_left (hmetric v) (inv_pos.mpr hc).le
    simpa only [inv_mul_cancel_left₀ hc.ne'] using hh
  simpa only [div_eq_mul_inv] using abs_metricTracePair0SAt_le_of_metric_le g h x hm T

end

end DifferentialGeometry.Geometry.Operator
