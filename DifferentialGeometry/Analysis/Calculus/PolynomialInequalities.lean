module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem weighted_sq_mul_le
    {Ca Cw A0 A1 y q : ℝ}
    (hCa : 0 ≤ Ca) (hCw : 0 ≤ Cw) (hy : 0 ≤ y) (hq : 0 ≤ q) :
    Ca * ((A0 + A1 * y) ^ 2 * (q ^ 2 + Cw * y ^ 2)) ≤
      (2 * Ca * A0 ^ 2) * q ^ 2 +
        (2 * Ca * A1 ^ 2 + 2 * Ca * Cw * (A0 ^ 2 + A1 ^ 2)) *
          (y + y * q + y ^ 2) ^ 2 := by
  let P : ℝ := y + y * q + y ^ 2
  have hyP : y ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hy (by
    dsimp only [P]
    nlinarith only [mul_nonneg hy hq, sq_nonneg y]) 2
  have hyqP : (y * q) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (mul_nonneg hy hq) (by
    dsimp only [P]
    nlinarith only [hy, mul_nonneg hy hq, sq_nonneg y]) 2
  have hy2P : (y ^ 2) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (sq_nonneg y) (by
    dsimp only [P]
    nlinarith only [hy, mul_nonneg hy hq, sq_nonneg y]) 2
  have hsum : (A0 + A1 * y) ^ 2 ≤ 2 * (A0 ^ 2 + (A1 * y) ^ 2) := by
    nlinarith only [sq_nonneg (A0 - A1 * y)]
  have hfac : 0 ≤ q ^ 2 + Cw * y ^ 2 :=
    add_nonneg (sq_nonneg q) (mul_nonneg hCw (sq_nonneg y))
  have hraw := mul_le_mul_of_nonneg_right hsum hfac
  have hraw' := mul_le_mul_of_nonneg_left hraw hCa
  have h1 : 2 * Ca * A1 ^ 2 * (y * q) ^ 2 ≤
      2 * Ca * A1 ^ 2 * P ^ 2 :=
    mul_le_mul_of_nonneg_left hyqP
      (mul_nonneg (mul_nonneg (by norm_num) hCa) (sq_nonneg A1))
  have h2 : 2 * Ca * Cw * A0 ^ 2 * y ^ 2 ≤
      2 * Ca * Cw * A0 ^ 2 * P ^ 2 :=
    mul_le_mul_of_nonneg_left hyP
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCa) hCw) (sq_nonneg A0))
  have h3 : 2 * Ca * Cw * A1 ^ 2 * (y ^ 2) ^ 2 ≤
      2 * Ca * Cw * A1 ^ 2 * P ^ 2 :=
    mul_le_mul_of_nonneg_left hy2P
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCa) hCw) (sq_nonneg A1))
  calc
    Ca * ((A0 + A1 * y) ^ 2 * (q ^ 2 + Cw * y ^ 2)) ≤
        Ca * (2 * (A0 ^ 2 + (A1 * y) ^ 2) * (q ^ 2 + Cw * y ^ 2)) := hraw'
    _ = (2 * Ca * A0 ^ 2) * q ^ 2 +
        2 * Ca * A1 ^ 2 * (y * q) ^ 2 +
        2 * Ca * Cw * A0 ^ 2 * y ^ 2 +
        2 * Ca * Cw * A1 ^ 2 * (y ^ 2) ^ 2 := by ring
    _ ≤ (2 * Ca * A0 ^ 2) * q ^ 2 +
        2 * Ca * A1 ^ 2 * P ^ 2 +
        2 * Ca * Cw * A0 ^ 2 * P ^ 2 +
        2 * Ca * Cw * A1 ^ 2 * P ^ 2 := by linarith only [h1, h2, h3]
    _ = (2 * Ca * A0 ^ 2) * q ^ 2 +
        (2 * Ca * A1 ^ 2 + 2 * Ca * Cw * (A0 ^ 2 + A1 ^ 2)) * P ^ 2 := by ring

end DifferentialGeometry.Analysis
