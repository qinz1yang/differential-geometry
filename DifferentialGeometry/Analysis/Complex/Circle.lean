module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem circle_mul_add_ne_zero {a b : ℂ} (h : ‖a‖ ≠ ‖b‖) (t : Circle) :
    a * (t : ℂ) + b ≠ 0 := by
  intro hzero
  have hb : b = -(a * (t : ℂ)) := by
    linear_combination hzero
  have hnorm : ‖b‖ = ‖a‖ := by
    rw [hb, norm_neg, norm_mul, Circle.norm_coe, mul_one]
  exact h hnorm.symm

theorem circle_coe_zpow_neg_mul_cancel (c : Circle) (e : ℤ) :
    ((c ^ (-e) : Circle) : ℂ) * ((c ^ e : Circle) : ℂ) = 1 := by
  rw [← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one]

theorem ZMod.toCircle_intCast_mul_eq_zpow {p : ℕ} [NeZero p] (e : ℤ) (j : ZMod p) :
    ZMod.toCircle ((e : ZMod p) * j) = ZMod.toCircle j ^ e := by
  rw [← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow]

theorem ZMod.toCircle_pow_card {p : ℕ} [NeZero p] (j : ZMod p) : ZMod.toCircle j ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

theorem circle_mul_zpow_mul_assoc (x y : Circle) (a b n : ℤ) :
    (x ^ a * y ^ b) ^ n = x ^ (a * n) * y ^ (b * n) := by
  rw [mul_zpow, ← zpow_mul, ← zpow_mul]

theorem circle_zpow_mul_zpow_mul (x y : Circle) (a b c e : ℤ) :
    x ^ a * y ^ b * (x ^ c * y ^ e) = x ^ (a + c) * y ^ (b + e) := by
  rw [zpow_add, zpow_add]
  ac_rfl

theorem circle_zpow_mul_congr (x y : Circle) {a b c e : ℤ} (h1 : a = c) (h2 : b = e) :
    x ^ a * y ^ b = x ^ c * y ^ e := by
  rw [h1, h2]

theorem coe_exp_pi : ((Circle.exp (Real.pi * 1) : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, mul_one]
  exact Complex.exp_pi_mul_I

end DifferentialGeometry.Analysis
