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

end DifferentialGeometry.Analysis.Real
