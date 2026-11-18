module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
public import DifferentialGeometry.Geometry.Comparison.GradientLipschitz
public import DifferentialGeometry.Geometry.Comparison.VectorAdaptedStability
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set
open _root_.Metric
open DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [MetricSpace M]
  [SigmaCompactSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem norm_tangent_eq_sqrt_gInner {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g) {q : M} (z : TangentSpace I q) :
    ‖z‖ = Real.sqrt (g.inner q z z) := by
  rw [norm_eq_sqrt_real_inner, hEnorm.inner_eq]

theorem norm_sub_le_of_gradFun_inner_le_on_ball (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {n : ℕ} [NeZero n] {D : M → EuclideanSpace ℝ (Fin n)} {x : M}
    {R L : ℝ}
    (hD : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 → ∀ y ∈ ball x (3 * R),
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun w => inner ℝ e (D w)) y)
    (hgrad : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 → ∀ y ∈ ball x (3 * R),
      Real.sqrt (g.inner y (gradFun g (fun w => inner ℝ e (D w)) y)
        (gradFun g (fun w => inner ℝ e (D w)) y)) ≤ L)
    {y z : M} (hy : y ∈ ball x R) (hz : z ∈ ball x R) :
    ‖D y - D z‖ ≤ L * dist y z := by
  by_cases h0 : D y - D z = 0
  · rw [h0, norm_zero]
    have hR : 0 < R := (dist_nonneg (x := y) (y := x)).trans_lt hy
    have hx : x ∈ ball x (3 * R) := mem_ball_self (by linarith)
    have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans
      (hgrad (EuclideanSpace.single 0 1) (by simp) x hx)
    positivity
  · set w := D y - D z with hw
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
    let e : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hwpos.ne']
    have h := DifferentialGeometry.Geometry.Comparison.abs_sub_le_of_gradFun_le_on_ball g hEnorm (u := fun v => inner ℝ e (D v))
      (hD e he) (hgrad e he) hy hz
    have hinner : inner ℝ e (D y) - inner ℝ e (D z) = ‖w‖ := by
      rw [← inner_sub_right, ← hw, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    rw [hinner, abs_of_pos hwpos] at h
    exact h

theorem vector_adapted_metric_clauses_of_gradient_bound (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {x : M} {J χ : M → EuclideanSpace ℝ (Fin 2)} {γ : ℝ}
    (hχx : χ x = 0)
    (hχL : ∀ y ∈ ball x 100, ∀ z ∈ ball x 100, dist (χ y) (χ z) ≤ (1 + γ / 4) * dist y z)
    (hχI : ∀ y ∈ ball x 100, infDist (χ y) (ball (0 : EuclideanSpace ℝ (Fin 2)) 100) ≤
      100 * (γ / 4))
    (hχI' : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 100, infDist w (χ '' ball x 100) ≤
      100 * (γ / 4))
    (hD : ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∀ y ∈ ball x 300,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun w => inner ℝ e (J w - χ w)) y)
    (hgrad : ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∀ y ∈ ball x 300,
      Real.sqrt (g.inner y (gradFun g (fun w => inner ℝ e (J w - χ w)) y)
        (gradFun g (fun w => inner ℝ e (J w - χ w)) y)) ≤ γ / 100) :
    (∀ y ∈ ball x 100, ∀ z ∈ ball x 100, dist (J y) (J z) ≤ (1 + γ) * dist y z) ∧
      (∀ y ∈ ball x 100, infDist (J y) (ball (J x) 100) ≤ 100 * γ) ∧
      ∀ w ∈ ball (J x) 100, infDist w (J '' ball x 100) ≤ 100 * γ := by
  have h300 : (3 : ℝ) * 100 = 300 := by norm_num
  refine DifferentialGeometry.Geometry.Comparison.vector_adapted_metric_clauses_of_perturbation
    hχx hχL hχI hχI' fun y hy z hz => ?_
  exact norm_sub_le_of_gradFun_inner_le_on_ball g hEnorm (D := fun w => J w - χ w) (R := 100)
    (by rw [h300]; exact hD) (by rw [h300]; exact hgrad) hy hz

end DifferentialGeometry.Geometry.Metric
