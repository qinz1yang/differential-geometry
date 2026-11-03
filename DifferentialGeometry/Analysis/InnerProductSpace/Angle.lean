module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem norm_sub_lt_four_mul_sin_half_of_arccos_inner_gt {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v v' w : V}
    (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) (hw : ‖w‖ = 1) {τ : ℝ}
    (hτ : 0 < τ) (hτπ : τ ≤ Real.pi)
    (h : Real.pi - τ < Real.arccos ⟪v, w⟫_ℝ)
    (h' : Real.pi - τ < Real.arccos ⟪v', w⟫_ℝ) :
    ‖v - v'‖ < 4 * Real.sin (τ / 2) := by
  have hsin : 0 < Real.sin (τ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos : Real.cos τ = 1 - 2 * Real.sin (τ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (τ / 2)
    rw [show 2 * (τ / 2) = τ by ring] at h2
    nlinarith [Real.sin_sq_add_cos_sq (τ / 2)]
  have hlt (u : V) (hu : ‖u‖ = 1)
      (hu' : Real.pi - τ < Real.arccos ⟪u, w⟫_ℝ) :
      ‖u + w‖ < 2 * Real.sin (τ / 2) := by
    have hx : ⟪u, w⟫_ℝ < -Real.cos τ := by
      by_contra hx
      have hle := Real.arccos_le_arccos (le_of_not_gt hx)
      rw [Real.arccos_neg, Real.arccos_cos hτ.le hτπ] at hle
      linarith
    have hexp : ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, w⟫_ℝ + ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_comm w u]
      ring
    have hsq : ‖u + w‖ ^ 2 < (2 * Real.sin (τ / 2)) ^ 2 := by
      rw [hexp, hu, hw]
      nlinarith [hx, hcos]
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have htri : ‖v - v'‖ ≤ ‖v + w‖ + ‖v' + w‖ := by
    have hsplit : v - v' = (v + w) - (v' + w) := by abel
    rw [hsplit]
    exact norm_sub_le _ _
  linarith [hlt v hv h, hlt v' hv' h']

end DifferentialGeometry.Analysis.InnerProductSpace
