module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem neg_two_inner_le_of_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (V W : E) {ε φ u v : ℝ}
    (hε : 0 ≤ ε) (hφ : 0 ≤ φ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hV : ‖V‖ ^ 2 ≤ ε * φ) (hW : ‖W‖ ^ 2 ≤ 4 * u * v) :
    -2 * inner ℝ V W ≤ φ * v + 4 * ε * u := by
  have hcs : -2 * inner ℝ V W ≤ 2 * (‖V‖ * ‖W‖) := by
    have h := neg_le_abs (inner ℝ V W)
    have h' := abs_real_inner_le_norm V W
    nlinarith
  have hVnn : 0 ≤ ‖V‖ := norm_nonneg V
  have hWnn : 0 ≤ ‖W‖ := norm_nonneg W
  have hprod : ‖V‖ ^ 2 * ‖W‖ ^ 2 ≤ (ε * φ) * (4 * u * v) :=
    mul_le_mul hV hW (sq_nonneg _) (by positivity)
  have hsq : (2 * (‖V‖ * ‖W‖)) ^ 2 ≤ (φ * v + 4 * ε * u) ^ 2 := by
    have h2 : 4 * ‖V‖ ^ 2 * ‖W‖ ^ 2 ≤ 4 * (ε * φ) * (4 * u * v) := by
      nlinarith only [hprod]
    have h3 : 4 * (ε * φ) * (4 * u * v) ≤ (φ * v + 4 * ε * u) ^ 2 := by
      nlinarith only [sq_nonneg (φ * v - 4 * ε * u)]
    nlinarith only [h2, h3]
  have hnonneg : 0 ≤ 2 * (‖V‖ * ‖W‖) := by positivity
  have htarget : 0 ≤ φ * v + 4 * ε * u := by positivity
  have hle : 2 * (‖V‖ * ‖W‖) ≤ φ * v + 4 * ε * u := by
    have h := sq_le_sq.mp hsq
    simpa only [abs_of_nonneg hnonneg, abs_of_nonneg htarget] using h
  linarith

end DifferentialGeometry.Analysis.InnerProductSpace

end
