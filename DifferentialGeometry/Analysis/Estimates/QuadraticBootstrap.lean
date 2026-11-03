module

public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace DifferentialGeometry
namespace Analysis
namespace Estimates

private theorem le_sqrt_mul_of_sq_le
    {a c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (h : a ^ 2 ≤ c * L ^ 2) :
    a ≤ Real.sqrt c * L := by
  have hsqrt : a ^ 2 ≤ (Real.sqrt c * L) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hc]
  exact le_of_sq_le_sq hsqrt (mul_nonneg (Real.sqrt_nonneg c) hL)

private theorem le_sqrt_mul_of_sq_le_mul
    {a b d P C L : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hsq : a ^ 2 ≤ b * d) (hb : b ≤ P * L) (hd_bound : d ≤ C * L) :
    a ≤ Real.sqrt (P * C) * L := by
  apply le_sqrt_mul_of_sq_le (mul_nonneg hP hC) hL
  calc
    a ^ 2 ≤ b * d := hsq
    _ ≤ (P * L) * (C * L) := mul_le_mul hb hd_bound hd (mul_nonneg hP hL)
    _ = (P * C) * L ^ 2 := by rw [mul_mul_mul_comm, ← pow_two]

private theorem le_sqrt_mul_of_sq_le_mul_add_sq
    {a b d G P C L : ℝ} (hG : 0 ≤ G) (hL : 0 ≤ L) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hsq : a ^ 2 ≤ G * (b ^ 2 + d ^ 2)) (hb_bound : b ≤ P * L)
    (hd_bound : d ≤ C * L) :
    a ≤ Real.sqrt (G * (P ^ 2 + C ^ 2)) * L := by
  apply le_sqrt_mul_of_sq_le
    (mul_nonneg hG (add_nonneg (sq_nonneg P) (sq_nonneg C))) hL
  have hb_sq : b ^ 2 ≤ P ^ 2 * L ^ 2 :=
    (pow_le_pow_left₀ hb hb_bound 2).trans_eq (mul_pow P L 2)
  have hd_sq : d ^ 2 ≤ C ^ 2 * L ^ 2 :=
    (pow_le_pow_left₀ hd hd_bound 2).trans_eq (mul_pow C L 2)
  calc
    a ^ 2 ≤ G * (b ^ 2 + d ^ 2) := hsq
    _ ≤ G * (P ^ 2 * L ^ 2 + C ^ 2 * L ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hb_sq hd_sq) hG
    _ = (G * (P ^ 2 + C ^ 2)) * L ^ 2 := by rw [← add_mul, mul_assoc]

private theorem top_order_cases
    {j n : ℕ} (hupper : j ≤ 2 * (n + 1)) (hlower : 2 * n + 1 ≤ j) :
    j = 2 * n + 1 ∨ j = 2 * n + 2 := by
  omega

theorem le_of_quadratic_bootstrap {f : ℕ → ℝ} {b C P G L : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hG : 0 ≤ G) (hL : 0 ≤ L) (hbnn : 0 ≤ b)
    (hb : b ≤ P * L) (hfnn : 0 ≤ f (2 * n))
    (hbase : ∀ i ≤ 2 * n, f i ≤ C * L)
    (hodd : f (2 * n + 1) ^ 2 ≤ b * f (2 * n))
    (heven : f (2 * n + 2) ^ 2 ≤ G * (b ^ 2 + f (2 * n) ^ 2)) :
    ∀ j ≤ 2 * (n + 1),
      f j ≤ max C (max (Real.sqrt (G * (P ^ 2 + C ^ 2))) (Real.sqrt (P * C))) * L := by
  intro j hj
  rcases Nat.lt_or_ge j (2 * n + 1) with hjlt | hjge
  · exact (hbase j (Nat.lt_succ_iff.mp hjlt)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
  · rcases top_order_cases hj hjge with rfl | rfl
    · exact (le_sqrt_mul_of_sq_le_mul hP hC hL hfnn hodd hb
        (hbase (2 * n) (le_refl _))).trans
        (mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
    · exact (le_sqrt_mul_of_sq_le_mul_add_sq hG hL hbnn hfnn heven hb
        (hbase (2 * n) (le_refl _))).trans
        (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_right _ _)) hL)

end Estimates
end Analysis
end DifferentialGeometry
