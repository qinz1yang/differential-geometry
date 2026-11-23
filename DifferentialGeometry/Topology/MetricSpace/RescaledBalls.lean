module

public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

set_option autoImplicit false

open Metric

namespace DifferentialGeometry
namespace Metric

theorem ball_rescale_subset_ball_of_le {X : Type*} (m : MetricSpace X)
    {c q : X} {R ρq b ζ T Λ' : ℝ} (hR : 0 < R) (hρq : 0 < ρq)
    (hq : @dist X m.toDist c q ≤ 10 * R) (hloc : T / 20 ≤ R / ρq)
    (hΛT : 20 * Λ' ≤ T) (hbΛ : b⁻¹ ≤ Λ') (hζΛ : ζ⁻¹ ≤ Λ') :
    (∀ x, @dist X (m.rescale ρq⁻¹ (inv_pos.mpr hρq)).toDist x q < b⁻¹ →
      @dist X m.toDist x c < 11 * R) ∧
    ∀ (lam : ℝ) (hlam : 0 < lam), Λ' ≤ lam →
      ∀ x, @dist X ((m.rescale R⁻¹ (inv_pos.mpr hR)).rescale lam hlam).toDist x q < ζ⁻¹ →
        @dist X m.toDist x c < 11 * R := by
  have hT' : Λ' ≤ R / ρq := by linarith
  have hqx : ∀ x : X, @dist X m.toDist x q < R → @dist X m.toDist x c < 11 * R := by
    intro x hx
    have ht := @dist_triangle X m.toPseudoMetricSpace x q c
    rw [@dist_comm X m.toPseudoMetricSpace q c] at ht
    linarith
  refine ⟨fun x hx => hqx x ?_, fun lam hlam hlamΛ x hx => hqx x ?_⟩
  · rw [MetricSpace.rescale_dist] at hx
    have h1 : @dist X m.toDist x q < b⁻¹ * ρq := by
      rw [inv_mul_lt_iff₀ hρq] at hx
      linarith
    have h2 : b⁻¹ * ρq ≤ R := by
      have := (le_div_iff₀ hρq).mp (hbΛ.trans hT')
      linarith
    linarith
  · rw [MetricSpace.rescale_dist, MetricSpace.rescale_dist] at hx
    have hζ1 : ζ⁻¹ ≤ lam := hζΛ.trans hlamΛ
    have h1 : lam * (R⁻¹ * @dist X m.toDist x q) < lam := hx.trans_le hζ1
    have h2 : R⁻¹ * @dist X m.toDist x q < 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    rw [inv_mul_lt_iff₀ hR] at h2
    linarith

theorem inv_mul_dist_lt_of_mem_ball {X : Type*} [MetricSpace X] {ρ : X → ℝ} {j x : X}
    {k : ℝ} (hj : 0 < ρ j) (hx : x ∈ ball j (k * ρ j)) : (ρ j)⁻¹ * dist x j < k := by
  rw [inv_mul_lt_iff₀ hj]
  have := mem_ball.mp hx
  linarith

end Metric
end DifferentialGeometry
