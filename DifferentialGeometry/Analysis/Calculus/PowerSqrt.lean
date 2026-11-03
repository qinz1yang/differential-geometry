module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem sqrt_mul_pow_triple {t : Real} (ht : 0 ≤ t) {i j k e : Nat}
    (hsum : i + j + k = 2 * e) (p q r : Real) :
    Real.sqrt (t ^ i * p) * Real.sqrt (t ^ j * q) * Real.sqrt (t ^ k * r) =
      t ^ e * (Real.sqrt p * Real.sqrt q * Real.sqrt r) := by
  have h1 : Real.sqrt (t ^ i) * Real.sqrt (t ^ j) = Real.sqrt (t ^ (i + j)) := by
    rw [← Real.sqrt_mul (pow_nonneg ht i), ← pow_add]
  have h2 : Real.sqrt (t ^ (i + j)) * Real.sqrt (t ^ k) = Real.sqrt (t ^ (i + j + k)) := by
    rw [← Real.sqrt_mul (pow_nonneg ht (i + j)), ← pow_add]
  have h3 : Real.sqrt (t ^ (i + j + k)) = t ^ e := by
    rw [hsum, two_mul, pow_add, Real.sqrt_mul_self (pow_nonneg ht e)]
  have hpow : Real.sqrt (t ^ i) * Real.sqrt (t ^ j) * Real.sqrt (t ^ k) = t ^ e := by
    rw [h1, h2, h3]
  rw [Real.sqrt_mul (pow_nonneg ht i), Real.sqrt_mul (pow_nonneg ht j),
    Real.sqrt_mul (pow_nonneg ht k), ← hpow]
  ring

end DifferentialGeometry.Analysis
