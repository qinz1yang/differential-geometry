module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology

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

theorem circle_zpow_involution_of_sign {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (z : Circle) :
    (z ^ ε) ^ ε = z := by
  rw [← zpow_mul]
  rcases hε with rfl | rfl <;> simp

theorem coe_exp_pi : ((Circle.exp (Real.pi * 1) : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, mul_one]
  exact Complex.exp_pi_mul_I

theorem Circle.coe_exp_add_int_mul_pi (θ : ℝ) (n : ℤ) :
    ((Circle.exp (θ + n * Real.pi) : Circle) : ℂ) = (-1) ^ n * (Circle.exp θ : ℂ) := by
  rw [Circle.exp_add, Circle.coe_mul, mul_comm, Circle.coe_exp (n * Real.pi)]
  have h : ((n * Real.pi : ℝ) : ℂ) * Complex.I = n * (Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_pi_mul_I]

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


theorem Circle.mul_zpow_pow (p : ℕ) (x v : Circle) (b : ℤ) :
    (x * v ^ b) ^ p = x ^ (p : ℤ) * (v ^ p) ^ b := by
  rw [mul_pow, ← zpow_natCast (v ^ b), ← zpow_mul, mul_comm b, zpow_mul]
  simp only [zpow_natCast]

theorem Circle.zpow_mul_zpow_eq_of_bezout (p : ℕ) (q : ℤ) (x v : Circle) {a b : ℤ}
    (h : a * p + b * q = 1) : x ^ (-q) * (v ^ p) ^ a * (x * v ^ b) ^ q = v := by
  rw [← zpow_natCast v p, ← zpow_mul, mul_zpow, ← zpow_mul, mul_comm (x ^ (-q)), mul_assoc,
    ← mul_assoc (x ^ (-q)) (x ^ q), ← zpow_add, neg_add_cancel, zpow_zero, one_mul, ← zpow_add,
    show (p : ℤ) * a + b * q = 1 by linarith, zpow_one]

theorem Circle.exp_zpow (a : ℝ) (n : ℤ) : Circle.exp a ^ n = Circle.exp (n * a) := by
  apply Circle.ext
  rw [Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
  push_cast
  ring_nf

theorem Complex.circle_pow_mul_ne_zero (a : ℝ) (k : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (Circle.exp a : ℂ) ^ k * w ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero _)) hw

theorem Complex.norm_one_add_div_one_add_conj {c : ℂ} (h : 1 + starRingEnd ℂ c ≠ 0) :
    ‖(1 + c) / (1 + starRingEnd ℂ c)‖ = 1 := by
  have e : 1 + starRingEnd ℂ c = starRingEnd ℂ (1 + c) := by simp
  have h' : 1 + c ≠ 0 := by
    intro h0
    apply h
    rw [e, h0, map_zero]
  rw [e, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 h')]

theorem Complex.one_le_normSq_one_add_of_re_nonneg {a : ℂ} (h : 0 ≤ a.re) :
    1 ≤ Complex.normSq (1 + a) := by
  rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    zero_add]
  nlinarith [sq_nonneg a.im]

theorem Complex.sub_conj_ne_zero_of_im_pos {v : ℂ} (hv : 0 < v.im) :
    v - starRingEnd ℂ v ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem Complex.eventually_im_add_ofReal_pos {z : ℂ} (hz : 0 < z.im) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < (z + t).im := by
  simpa using hz

theorem Complex.im_neg_conj (u : ℂ) : (-starRingEnd ℂ u).im = u.im := by simp

theorem Complex.exists_circle_sq_eq_of_norm_eq_one {k : ℂ} (hk : ‖k‖ = 1) :
    ∃ κ : Circle, (κ : ℂ) ^ 2 = k := by
  refine ⟨Circle.exp (Complex.arg k / 2), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I k
  rw [hk, Complex.ofReal_one, one_mul] at h
  rw [Circle.coe_exp, ← Complex.exp_nat_mul]
  convert h using 2
  push_cast
  ring

theorem Complex.exists_mul_eq_of_cross_eq {a b c d : ℂ} (hab : a ≠ 0 ∨ b ≠ 0)
    (h : c * b = a * d) : ∃ k, c = k * a ∧ d = k * b := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    refine ⟨d / b, ?_, by field_simp⟩
    rw [ha, zero_mul] at h
    rw [ha, mul_zero]
    exact (mul_eq_zero.mp h).resolve_right hb
  · refine ⟨c / a, by field_simp, ?_⟩
    field_simp
    linear_combination -h

theorem Complex.mul_div_norm_of_pos_of_norm_eq_one {z : ℂ} {a : ℝ} (ha : 0 < a)
    (hz : ‖z‖ = 1) : (a : ℂ) * z / (‖(a : ℂ) * z‖ : ℂ) = z := by
  rw [norm_mul, Complex.norm_real, hz, mul_one, Real.norm_of_nonneg ha.le,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ha.ne')]

end DifferentialGeometry.Analysis

namespace Complex

open scoped ComplexConjugate

theorem circle_exp_pow_eq_one {p : ℕ} (hp : 0 < p) :
    (Circle.exp (-2 * Real.pi / p) : ℂ) ^ p = 1 := by
  rw [← Circle.coe_pow, ← zpow_natCast, ← Circle.exp_intCast_mul]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [show (((p : ℤ) : ℝ)) * (-2 * Real.pi / p) = -(2 * Real.pi) by push_cast; field_simp,
    Circle.exp_neg, Circle.exp_two_pi, inv_one, Circle.coe_one]

theorem norm_eq_one_of_conj_mul_self {u : ℂ} (hu : conj u * u = 1) : ‖u‖ = 1 := by
  have h := congrArg Complex.re hu
  rw [← Complex.normSq_eq_conj_mul_self] at h
  simp only [ofReal_re, one_re] at h
  have h0 : 0 ≤ ‖u‖ := norm_nonneg u
  have : ‖u‖ ^ 2 = 1 := by rw [Complex.sq_norm]; exact h
  nlinarith

theorem ofReal_norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem re_sq_add_im_sq_eq_of_norm_eq {u : ℂ} {S : ℝ} (h : ‖u‖ = S) :
    u.re ^ 2 + u.im ^ 2 = S ^ 2 := by
  rw [← h, Complex.sq_norm, normSq_apply]
  ring

theorem eq_ofReal_re_of_im_eq_zero {ζ : ℂ} (hY : ζ.im = 0) : ζ = (ζ.re : ℂ) := by
  apply Complex.ext <;> simp [hY]

theorem pos_norm_add_re {W : ℂ} (h : W.im ≠ 0 ∨ 0 < W.re) : 0 < ‖W‖ + W.re := by
  have h1 : |W.re| ≤ ‖W‖ := Complex.abs_re_le_norm W
  rcases h with h | h
  · have h2 : |W.re| < ‖W‖ := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, Complex.sq_norm,
        Complex.normSq_apply]
      have : 0 < W.im * W.im := mul_self_pos.2 h
      nlinarith
    linarith [neg_abs_le W.re]
  · linarith [le_abs_self W.re]

theorem pos_norm_add_re_of_re_nonneg {w : ℂ} (hw : w ≠ 0) (hre : 0 ≤ w.re) : 0 < ‖w‖ + w.re := by
  have := norm_pos_iff.2 hw
  linarith

theorem norm_mul_ofReal_mul_exp_lt_one {u : ℂ} {ϖ : ℝ} (hu : ‖u‖ = 1) (hϖ0 : 0 ≤ ϖ)
    (hϖ1 : ϖ < 1) (φ : ℝ) : ‖u * ((ϖ : ℂ) * exp ((φ : ℂ) * I))‖ < 1 := by
  rw [norm_mul, hu, one_mul, norm_mul, _root_.Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hϖ0]
  exact hϖ1

theorem ne_zero_of_pos_norm_add_re {ζ : ℂ} (h : 0 < ‖ζ‖ + ζ.re) : ζ ≠ 0 := by
  rintro rfl
  simp at h

theorem re_pos_of_norm_add_re_pos_of_im_eq_zero {w : ℂ} (h : 0 < ‖w‖ + w.re) (hi : w.im = 0) :
    0 < w.re := by
  have hn : ‖w‖ = |w.re| := by
    rw [← Complex.re_add_im w, hi]
    simp
  rw [hn] at h
  rcases le_or_gt 0 w.re with h' | h'
  · rcases h'.lt_or_eq with h'' | h''
    · exact h''
    · rw [← h''] at h
      simp at h
  · rw [abs_of_neg h'] at h
    linarith

theorem add_re_nonneg_and_sub_re_nonneg {w : ℂ} {S : ℝ} (h : ‖w‖ = S) :
    0 ≤ S + w.re ∧ 0 ≤ S - w.re := by
  have habs := Complex.abs_re_le_norm w
  rw [h] at habs
  constructor <;> linarith only [habs, le_abs_self w.re, neg_abs_le w.re]

theorem add_re_pos_and_sub_re_pos {w : ℂ} {S : ℝ} (h : ‖w‖ = S) (hJ : w.im ≠ 0) :
    0 < S + w.re ∧ 0 < S - w.re := by
  have habs := Complex.abs_re_lt_norm.2 hJ
  rw [h] at habs
  constructor <;> linarith only [habs, le_abs_self w.re, neg_abs_le w.re]

theorem im_add_ofReal_mul_sub (a b : ℂ) (s : ℝ) :
    (a + (s : ℂ) * (b - a)).im = (1 - s) * a.im + s * b.im := by
  simp only [add_im, mul_im, ofReal_re, ofReal_im, sub_im, sub_re, zero_mul, add_zero]
  ring

theorem one_add_ne_zero_of_re_nonneg {w : ℂ} (h : 0 ≤ w.re) : 1 + w ≠ 0 := by
  intro h'
  have := congrArg Complex.re h'
  simp only [add_re, one_re, zero_re] at this
  linarith

end Complex
