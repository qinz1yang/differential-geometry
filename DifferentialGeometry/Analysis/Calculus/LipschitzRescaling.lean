module

public import DifferentialGeometry.Analysis.FunctionalAnalysis.ContinuousLinearMap.ClosedBall

@[expose] public section

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

theorem exists_lipschitzWith_comp_closedBallMap
    {P X V A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup A]
    (J : X →L[ℝ] V) {R : ℝ} (hR : 0 < R)
    (a : P → ℝ → Metric.closedBall (0 : V) R → A) (q : A) (C : ℝ≥0)
    (s : Set ℝ)
    (ha : ∀ p, LipschitzWith C (fun z : ℝ × Metric.closedBall (0 : V) R => a p z.1 z.2))
    (hclose : ∀ p t, t ∈ s → ∀ z, ‖a p t z - q‖ ≤ (C : ℝ) * (2 * R)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hJρ : ‖J‖ * ρ ≤ R,
      ρ = R / (1 + ‖J‖) ∧ ρ ≤ R ∧
      (∀ p t, t ∈ s → ∀ z w : Metric.closedBall (0 : X) ρ,
        ‖a p t (J.closedBallMap hJρ z) - a p t (J.closedBallMap hJρ w)‖ ≤
          ((C : ℝ) * ‖J‖) * ‖(z : X) - (w : X)‖) ∧
      (∀ p t, t ∈ s → ∀ z : Metric.closedBall (0 : X) ρ,
        ‖a p t (J.closedBallMap hJρ z) - q‖ ≤ 2 * (C : ℝ) * (1 + ‖J‖) * ρ) ∧
      (∀ p, ContinuousOn (fun z : ℝ × Metric.closedBall (0 : X) ρ =>
        a p z.1 (J.closedBallMap hJρ z.2)) (s ×ˢ univ)) := by
  let ρ := R / (1 + ‖J‖)
  have hden : 0 < 1 + ‖J‖ := by positivity
  have hρ : 0 < ρ := div_pos hR hden
  have hρeq : (1 + ‖J‖) * ρ = R := by
    dsimp only [ρ]
    field_simp
  have hρR : ρ ≤ R := by nlinarith [norm_nonneg J]
  have hJρ : ‖J‖ * ρ ≤ R := by nlinarith
  refine ⟨ρ, hρ, hJρ, rfl, hρR, ?_, ?_, ?_⟩
  · intro p t _ z w
    exact ((ha p).norm_sub_time_precomp_closedBall J hJρ t z w).trans
      (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (J.le_opNorm ((z : X) - (w : X))) C.coe_nonneg)
  · intro p t ht z
    calc
      _ ≤ (C : ℝ) * (2 * R) := hclose p t ht _
      _ = 2 * (C : ℝ) * (1 + ‖J‖) * ρ := by rw [← hρeq]; ring
  · intro p
    exact ((ha p).prod_precomp_closedBall J hJρ).continuous.continuousOn

end DifferentialGeometry.Analysis

end
