module

public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem sectional_ball_of_buffer {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X) {p : X} {r R κ : ℝ}
    (h : ∀ y ∈ ball p r, SectionalBoundedBelowAt g y (-(r ^ 2)⁻¹)) (hR : R ≤ r)
    (hκ : κ ≤ -(r ^ 2)⁻¹) : ∀ y ∈ ball p R, SectionalBoundedBelowAt g y κ :=
  fun y hy => (h y (_root_.Metric.ball_subset_ball hR hy)).mono hκ

theorem regional_sectional_forms {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X) {p : X} {r Δ κ b β₁ β₂ : ℝ}
    (hr : 0 < r) (hΔ : 1 ≤ Δ) (hκ : 0 < κ) (hb : 0 < b) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hbuf : ∀ L, 0 < L → L ≤ (3 * 2000000 + 2 / 3) + (3 * 2000000 + 2 / 3) * Δ +
        4 * (1 + 2 * 2000000 + 1 / 3) * Δ + (10000 * Δ + κ⁻¹) + b⁻¹ + β₁⁻¹ + β₂⁻¹ →
      ∀ y ∈ ball p (L * r), SectionalBoundedBelowAt g y (-((L * r) ^ 2)⁻¹)) :
    (∀ y ∈ ball p (β₂⁻¹ * r), SectionalBoundedBelowAt g y (-(β₂ ^ 2 * r⁻¹ ^ 2))) ∧
    (∀ y ∈ ball p ((3 * 2000000 + 2 / 3) * r),
      SectionalBoundedBelowAt g y (-((2000000 * r) ^ 2)⁻¹)) ∧
    (∀ y ∈ ball p (β₁⁻¹ * r), SectionalBoundedBelowAt g y (-(β₁ / r) ^ 2)) ∧
    (∀ y ∈ ball p ((3 * 2000000 + 2 / 3) * (Δ * r)),
      SectionalBoundedBelowAt g y (-((2000000 * (Δ * r)) ^ 2)⁻¹)) ∧
    (∀ z ∈ ball p (10000 * (Δ * r)), SectionalBoundedBelowAt g z (-(κ / r) ^ 2)) ∧
    (∀ z ∈ ball p (b⁻¹ * r), SectionalBoundedBelowAt g z (-(b / r) ^ 2)) ∧
    (∀ y ∈ ball p (4 * (1 + 2 * 2000000 + 1 / 3) * Δ * r),
      SectionalBoundedBelowAt g y (-((4 * (1 + 2 * 2000000 + 1 / 3) * Δ * r) ^ 2)⁻¹)) := by
  have hΔpos : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hκi : 0 < κ⁻¹ := inv_pos.mpr hκ
  have hbi : 0 < b⁻¹ := inv_pos.mpr hb
  have hβ1i : 0 < β₁⁻¹ := inv_pos.mpr hβ₁
  have hβ2i : 0 < β₂⁻¹ := inv_pos.mpr hβ₂
  have hc1Δ : 0 < (3 * 2000000 + 2 / 3) * Δ := by positivity
  have hc2Δ : 0 < 4 * (1 + 2 * 2000000 + 1 / 3) * Δ := by positivity
  have h4Δ : 0 < 10000 * Δ := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine sectional_ball_of_buffer g (hbuf β₂⁻¹ hβ2i (le_add_of_nonneg_left (by positivity))) le_rfl (le_of_eq ?_)
    simp only [mul_pow, mul_inv_rev, inv_pow, inv_inv, mul_comm]
  · refine sectional_ball_of_buffer g (hbuf (3 * 2000000 + 2 / 3) (by norm_num)
      (by
      calc
        (3 * 2000000 + 2 / 3) ≤ (3 * 2000000 + 2 / 3) + (3 * 2000000 + 2 / 3) * Δ := le_add_of_nonneg_right hc1Δ.le
        _ ≤ _ := le_add_of_nonneg_right hc2Δ.le
        _ ≤ _ := le_add_of_nonneg_right (add_pos h4Δ hκi).le
        _ ≤ _ := le_add_of_nonneg_right hbi.le
        _ ≤ _ := le_add_of_nonneg_right hβ1i.le
        _ ≤ _ := le_add_of_nonneg_right hβ2i.le)) le_rfl ?_
    rw [neg_le_neg_iff]
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (by norm_num) hr.le
  · refine sectional_ball_of_buffer g (hbuf β₁⁻¹ hβ1i (by
      calc
        β₁⁻¹ ≤ (3 * 2000000 + 2 / 3) + (3 * 2000000 + 2 / 3) * Δ + 4 * (1 + 2 * 2000000 + 1 / 3) * Δ + (10000 * Δ + κ⁻¹) + b⁻¹ + β₁⁻¹ := le_add_of_nonneg_left (by positivity)
        _ ≤ _ := le_add_of_nonneg_right hβ2i.le)) le_rfl (le_of_eq ?_)
    simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow, inv_inv, mul_comm]
  · have h := hbuf ((3 * 2000000 + 2 / 3) * Δ) hc1Δ (by
      calc
        (3 * 2000000 + 2 / 3) * Δ ≤ (3 * 2000000 + 2 / 3) + (3 * 2000000 + 2 / 3) * Δ := le_add_of_nonneg_left (by norm_num)
        _ ≤ _ := le_add_of_nonneg_right hc2Δ.le
        _ ≤ _ := le_add_of_nonneg_right (add_pos h4Δ hκi).le
        _ ≤ _ := le_add_of_nonneg_right hbi.le
        _ ≤ _ := le_add_of_nonneg_right hβ1i.le
        _ ≤ _ := le_add_of_nonneg_right hβ2i.le)
    rw [mul_assoc] at h
    refine sectional_ball_of_buffer g h le_rfl ?_
    rw [neg_le_neg_iff]
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_pos hΔpos hr).le
  · refine sectional_ball_of_buffer g (hbuf (10000 * Δ + κ⁻¹) (by positivity)
      (by
      calc
        (10000 * Δ + κ⁻¹) ≤ (3 * 2000000 + 2 / 3) + (3 * 2000000 + 2 / 3) * Δ + 4 * (1 + 2 * 2000000 + 1 / 3) * Δ + (10000 * Δ + κ⁻¹) := le_add_of_nonneg_left (by positivity)
        _ ≤ _ := le_add_of_nonneg_right hbi.le
        _ ≤ _ := le_add_of_nonneg_right hβ1i.le
        _ ≤ _ := le_add_of_nonneg_right hβ2i.le)) ?_ ?_
    · rw [add_mul, mul_assoc]
      exact le_add_of_nonneg_right (mul_pos hκi hr).le
    · rw [neg_le_neg_iff]
      have hκρ : (κ / r) ^ 2 = ((r / κ) ^ 2)⁻¹ := by rw [← inv_pow, inv_div]
      rw [hκρ]
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h4Δ.le) hr.le
  · refine sectional_ball_of_buffer g (hbuf b⁻¹ hbi (by
      calc
        b⁻¹ ≤ (3 * 2000000 + 2 / 3) + (3 * 2000000 + 2 / 3) * Δ + 4 * (1 + 2 * 2000000 + 1 / 3) * Δ + (10000 * Δ + κ⁻¹) + b⁻¹ := le_add_of_nonneg_left (by positivity)
        _ ≤ _ := le_add_of_nonneg_right hβ1i.le
        _ ≤ _ := le_add_of_nonneg_right hβ2i.le)) le_rfl (le_of_eq ?_)
    simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow, inv_inv, mul_comm]
  · exact hbuf _ hc2Δ (by
      calc
        4 * (1 + 2 * 2000000 + 1 / 3) * Δ ≤ (3 * 2000000 + 2 / 3) + (3 * 2000000 + 2 / 3) * Δ + 4 * (1 + 2 * 2000000 + 1 / 3) * Δ := le_add_of_nonneg_left (by positivity)
        _ ≤ _ := le_add_of_nonneg_right (add_pos h4Δ hκi).le
        _ ≤ _ := le_add_of_nonneg_right hbi.le
        _ ≤ _ := le_add_of_nonneg_right hβ1i.le
        _ ≤ _ := le_add_of_nonneg_right hβ2i.le)

end DifferentialGeometry.Geometry.Collapse
