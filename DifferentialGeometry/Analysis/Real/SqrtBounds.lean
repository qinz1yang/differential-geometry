module

public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Real

theorem le_sqrt_mul_of_sq_le_mul_sq {X B K : ℝ} (hX : 0 ≤ X) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (h : X ^ 2 ≤ B * K ^ 2) : X ≤ Real.sqrt B * K := by
  have hR : 0 ≤ Real.sqrt B * K := mul_nonneg (Real.sqrt_nonneg B) hK
  have hsq : X ^ 2 ≤ (Real.sqrt B * K) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hB]
  exact (sq_le_sq₀ hX hR).mp hsq

theorem le_sq_of_sqrt_le_mul_max {N C R M : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hsqrt : Real.sqrt N ≤ C * max R 1) (hR : R ≤ 2 * M) (hM : 1 ≤ M) :
    N ≤ (2 * C * M) ^ 2 := by
  have hmax : max R 1 ≤ 2 * M := max_le hR (by linarith)
  have h1 : Real.sqrt N ≤ 2 * C * M := hsqrt.trans (by nlinarith)
  calc N = Real.sqrt N ^ 2 := (Real.sq_sqrt hN).symm
    _ ≤ (2 * C * M) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

end DifferentialGeometry.Analysis.Real
