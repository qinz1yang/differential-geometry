module

public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold
open scoped Manifold Topology

namespace DifferentialGeometry.Geometry.Operator

theorem four_div_mul_norm_sq_le_metric_gradient_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric (𝓘(ℝ, E)) E) (f : E → ℝ) (x z : E) {M : ℝ}
    (hgrad : g.inner x (gradientFun g f x) z = -2 * ‖z‖ ^ 2)
    (hM : 0 < M)
    (hmetric : ∀ v, g.inner x v v ≤ M * ‖v‖ ^ 2) :
    (4 / M) * ‖z‖ ^ 2 ≤
      g.inner x (gradientFun g f x) (gradientFun g f x) := by
  let V := gradientFun g f x
  let q : ℝ := g.inner x V V
  have hq : 0 ≤ q := metric_inner_self_nonneg g x V
  by_cases hz : z = 0
  · have hzsq : ‖z‖ ^ 2 = 0 := by simp [hz]
    rw [hzsq, mul_zero]
    exact hq
  · have hzsq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hgradV : g.inner x V z = -2 * ‖z‖ ^ 2 := by
      simpa only [V] using hgrad
    have hcs :=
      DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
        g x V z
    rw [hgradV] at hcs
    have hprod : (4 * ‖z‖ ^ 2) * ‖z‖ ^ 2 ≤ (q * M) * ‖z‖ ^ 2 := by
      calc
        (4 * ‖z‖ ^ 2) * ‖z‖ ^ 2 = (-2 * ‖z‖ ^ 2) ^ 2 := by ring
        _ ≤ q * g.inner x z z := hcs
        _ ≤ q * (M * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hmetric z) hq
        _ = (q * M) * ‖z‖ ^ 2 := by ring
    have hcancel : 4 * ‖z‖ ^ 2 ≤ q * M :=
      (mul_le_mul_iff_left₀ hzsq).mp hprod
    calc
      (4 / M) * ‖z‖ ^ 2 = (4 * ‖z‖ ^ 2) / M := by ring
      _ ≤ q := (div_le_iff₀ hM).mpr hcancel

end DifferentialGeometry.Geometry.Operator
