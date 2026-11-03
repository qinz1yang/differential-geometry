module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Estimates

theorem inner_add_comp_le {H H' : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup H'] (D : H → H') (A0 : H → H) (A1 : H' → H)
    {B0 B1 : ℝ}
    (hA0 : ∀ W : H, ‖A0 W‖ ≤ B0 * ‖W‖)
    (hA1 : ∀ U : H', ‖A1 U‖ ≤ B1 * ‖U‖) (W : H) :
    inner ℝ W (A0 W + A1 (D W)) ≤
      (1 / 4) * ‖D W‖ ^ 2 + (B0 + B1 ^ 2) * ‖W‖ ^ 2 := by
  have hinner : inner ℝ W (A0 W + A1 (D W)) ≤
      B0 * ‖W‖ ^ 2 + B1 * ‖W‖ * ‖D W‖ := by
    calc inner ℝ W (A0 W + A1 (D W)) ≤ ‖W‖ * ‖A0 W + A1 (D W)‖ :=
          real_inner_le_norm W (A0 W + A1 (D W))
      _ ≤ ‖W‖ * (‖A0 W‖ + ‖A1 (D W)‖) := by
          gcongr
          exact norm_add_le (A0 W) (A1 (D W))
      _ ≤ ‖W‖ * (B0 * ‖W‖ + B1 * ‖D W‖) := by
          gcongr
          · exact hA0 W
          · exact hA1 (D W)
      _ = B0 * ‖W‖ ^ 2 + B1 * ‖W‖ * ‖D W‖ := by ring
  have hyoung : B1 * ‖W‖ * ‖D W‖ ≤
      (1 / 4) * ‖D W‖ ^ 2 + B1 ^ 2 * ‖W‖ ^ 2 := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖D W‖ - B1 * ‖W‖)]
  nlinarith [hinner, hyoung, sq_nonneg ‖W‖]

end DifferentialGeometry.Analysis.Estimates
