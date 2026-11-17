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

theorem Circle.coe_exp_re (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem Circle.coe_exp_im (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem Circle.coe_exp_sq (θ : ℝ) :
    ((Circle.exp θ : Circle) : ℂ) ^ 2 = ((Circle.exp (2 * θ) : Circle) : ℂ) := by
  rw [two_mul, Circle.exp_add, Circle.coe_mul, sq]

theorem norm_add_real_eq_norm_one_add {a : ℝ} (u : Circle) :
    ‖(u : ℂ) + a‖ = ‖1 + (a : ℂ) * u‖ := by
  have hu := Circle.normSq_coe u
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  rw [Complex.normSq_apply] at hu
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero,
    zero_add]
  linear_combination (1 - a * a) * hu

theorem Complex.one_add_ofReal_mul_circle_ne_zero {a : ℝ} (ha : |a| < 1) (u : Circle) :
    1 + (a : ℂ) * u ≠ 0 := by
  intro h0
  have h1 : ‖(a : ℂ) * u‖ = |a| := by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have h2 : (a : ℂ) * u = -1 := by linear_combination h0
  rw [h2, norm_neg, norm_one] at h1
  linarith

theorem re_sq_add_im_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  nlinarith

theorem abs_re_le {z : ℂ} (hz : ‖z‖ = 1) : |z.re| ≤ 1 := by
  rw [← hz]
  exact Complex.abs_re_le_norm z

theorem one_le_of_abs {z : ℂ} {s : ℝ} (hz : ‖z‖ = 1) (hs : |s| ≤ 1) : 1 ≤ 2 + s * z.re := by
  have h3 : |s * z.re| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg s, abs_nonneg z.re, abs_re_le hz]
  linarith [neg_abs_le (s * z.re)]

theorem sq_add_one_eq {v : ℂ} (hv : ‖v‖ = 1) : v ^ 2 + 1 = (2 * v.re) • v := by
  have h1 : v * starRingEnd ℂ v = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
    norm_num
  have h2 : v + starRingEnd ℂ v = ((2 * v.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  rw [Complex.real_smul, ← h2, ← h1]
  ring

theorem norm_real_mul_circle {r : ℝ} (hr : 0 ≤ r) (u : Circle) : ‖(r : ℂ) * (u : ℂ)‖ = r := by
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr]

end DifferentialGeometry.Analysis
