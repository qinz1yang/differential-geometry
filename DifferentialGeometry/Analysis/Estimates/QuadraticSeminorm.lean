module

public import DifferentialGeometry.Analysis.Estimates.ProductBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem quadratic_seminorm_five_term_weighted_le {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (q : V → ℝ) (_hq : ∀ x, 0 ≤ q x) (hadd : ∀ x y, q (x + y) ≤ 2 * (q x + q y))
    (hsmul : ∀ (c : ℝ) (x : V), q (c • x) = c ^ 2 * q x)
    {Y1 Y2 Y3 Y4 Y5 : V} {Z1 Z2 Z3 Z4 Z5 : ℝ}
    (hZ1 : 0 ≤ Z1) (hZ2 : 0 ≤ Z2) (hZ3 : 0 ≤ Z3) (hZ4 : 0 ≤ Z4) (hZ5 : 0 ≤ Z5)
    (hY1 : q Y1 ≤ Z1 ^ 2) (hY2 : q Y2 ≤ Z2 ^ 2) (hY3 : q Y3 ≤ Z3 ^ 2)
    (hY4 : q Y4 ≤ Z4 ^ 2) (hY5 : q Y5 ≤ Z5 ^ 2) :
    q (((((-2 : ℝ) • Y1 + Y2) + Y3) + Y4) + Y5) ≤
      (4 * (2 * Z1 + Z2 + Z3 + Z4 + Z5)) ^ 2 := by
  have hj1 : q ((-2 : ℝ) • Y1) ≤ (2 * Z1) ^ 2 := by
    rw [hsmul]
    have h4 : ((-2 : ℝ)) ^ 2 = 4 := by norm_num
    have he : (2 * Z1) ^ 2 = 4 * Z1 ^ 2 := by ring
    rw [h4, he]
    exact mul_le_mul_of_nonneg_left hY1 (by norm_num)
  have h12 : q ((-2 : ℝ) • Y1 + Y2) ≤ 2 * ((2 * Z1) ^ 2 + Z2 ^ 2) := by
    exact (hadd ((-2 : ℝ) • Y1) Y2).trans
      (mul_le_mul_of_nonneg_left (add_le_add hj1 hY2) (by norm_num))
  have h123 : q (((-2 : ℝ) • Y1 + Y2) + Y3) ≤
      2 * (2 * ((2 * Z1) ^ 2 + Z2 ^ 2) + Z3 ^ 2) := by
    exact (hadd ((-2 : ℝ) • Y1 + Y2) Y3).trans
      (mul_le_mul_of_nonneg_left (add_le_add h12 hY3) (by norm_num))
  have h1234 : q ((((-2 : ℝ) • Y1 + Y2) + Y3) + Y4) ≤
      2 * (2 * (2 * ((2 * Z1) ^ 2 + Z2 ^ 2) + Z3 ^ 2) + Z4 ^ 2) := by
    exact (hadd (((-2 : ℝ) • Y1 + Y2) + Y3) Y4).trans
      (mul_le_mul_of_nonneg_left (add_le_add h123 hY4) (by norm_num))
  have hfin : q (((((-2 : ℝ) • Y1 + Y2) + Y3) + Y4) + Y5) ≤
      2 * (2 * (2 * (2 * ((2 * Z1) ^ 2 + Z2 ^ 2) + Z3 ^ 2) + Z4 ^ 2) + Z5 ^ 2) := by
    exact (hadd ((((-2 : ℝ) • Y1 + Y2) + Y3) + Y4) Y5).trans
      (mul_le_mul_of_nonneg_left (add_le_add h1234 hY5) (by norm_num))
  have h2g : (0 : ℝ) ≤ 2 * Z1 := mul_nonneg (by norm_num) hZ1
  have hsq : (2 * Z1) ^ 2 + Z2 ^ 2 + Z3 ^ 2 + Z4 ^ 2 + Z5 ^ 2 ≤
      (2 * Z1 + Z2 + Z3 + Z4 + Z5) ^ 2 := by
    have e1 := sq_add_sq_le_sq_add_of_nonneg (a := 2 * Z1) (b := Z2) h2g hZ2
    have e2 := sq_add_sq_le_sq_add_of_nonneg (a := 2 * Z1 + Z2) (b := Z3) (add_nonneg h2g hZ2) hZ3
    have e3 := sq_add_sq_le_sq_add_of_nonneg (a := 2 * Z1 + Z2 + Z3) (b := Z4)
      (add_nonneg (add_nonneg h2g hZ2) hZ3) hZ4
    have e4 := sq_add_sq_le_sq_add_of_nonneg (a := 2 * Z1 + Z2 + Z3 + Z4) (b := Z5)
      (add_nonneg (add_nonneg (add_nonneg h2g hZ2) hZ3) hZ4) hZ5
    linarith only [e1, e2, e3, e4]
  have hexp : 2 * (2 * (2 * (2 * ((2 * Z1) ^ 2 + Z2 ^ 2) + Z3 ^ 2) + Z4 ^ 2) + Z5 ^ 2) ≤
      16 * ((2 * Z1) ^ 2 + Z2 ^ 2 + Z3 ^ 2 + Z4 ^ 2 + Z5 ^ 2) := by
    linarith only [sq_nonneg Z3, sq_nonneg Z4, sq_nonneg Z5]
  exact hfin.trans (hexp.trans ((mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_eq (by ring)))

end DifferentialGeometry.Analysis
