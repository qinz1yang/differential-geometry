module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.Angle
public import DifferentialGeometry.Analysis.Complex.Cayley
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Complex Set

namespace DifferentialGeometry.Analysis

theorem norm_cosh_sq (s θ : ℝ) :
    ‖Complex.cosh ((s : ℂ) + (θ : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh s ^ 2 + Real.cos θ ^ 2 := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_add_mul_I]
  nlinarith [Real.cosh_sq s, Real.sin_sq_add_cos_sq θ]

theorem norm_smul_circle {r : ℝ} (hr : 0 ≤ r) (z : Circle) : ‖r • (z : ℂ)‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, Circle.norm_coe, mul_one]

theorem circleExp_neg_mul_real_mul (a t ρ : ℝ) :
    (Circle.exp (-(2 * Real.pi * a)) : ℂ) * ((ρ : ℂ) * Circle.exp (2 * Real.pi * t)) =
      (ρ : ℂ) * Circle.exp (2 * Real.pi * (t - a)) := by
  rw [mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add]
  congr 3
  ring

theorem arg_circleExp_neg_mul {a t ρ : ℝ} (hρ : 0 < ρ) (h : |2 * Real.pi * (t - a)| < Real.pi) :
    Complex.arg ((Circle.exp (-(2 * Real.pi * a)) : ℂ) *
      ((ρ : ℂ) * Circle.exp (2 * Real.pi * t))) = 2 * Real.pi * (t - a) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [circleExp_neg_mul_real_mul, Complex.arg_real_mul _ hρ, Circle.arg_exp h1 h2.le]

theorem const_of_angle {S : Set ℂ} (hS : IsPreconnected S) {T : ℂ → ℝ} (hT : ContinuousOn T S)
    {θ : ℝ} (h : ∀ z ∈ S, (T z : Real.Angle) = θ) {z₀ z : ℂ} (hz₀ : z₀ ∈ S) (hz : z ∈ S) :
    T z = T z₀ := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  set f : ℂ → ℝ := fun w => (T w - θ) / (2 * Real.pi) with hf
  have hmaps : MapsTo f S (range ((↑) : ℤ → ℝ)) := by
    intro w hw
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (h w hw)
    exact ⟨k, by rw [hf]; simp only; rw [hk]; field_simp⟩
  have hc : ContinuousOn f S := (hT.sub continuousOn_const).div_const _
  have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
  have := hS.constant_of_mapsTo hdisc hc hmaps hz hz₀
  simp only [hf] at this
  field_simp at this
  linarith

theorem continuousAt_one_sub_mul_arg (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z)
    (hre : 0 < (1 - c * f z).re) : ContinuousAt (fun w => arg (1 - c * f w)) z := by
  have h1 : ContinuousAt (fun w => 1 - c * f w) z :=
    continuousAt_const.sub (continuousAt_const.mul hf)
  exact ContinuousAt.comp (f := fun w => 1 - c * f w) (continuousAt_arg (Or.inl hre)) h1

theorem arg_eq_arctan_of_re_pos {z : ℂ} (h : 0 < z.re) : arg z = Real.arctan (z.im / z.re) := by
  have hb := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  rw [← tan_arg, Real.arctan_tan hb.1 hb.2]

theorem arg_add_arg_eq {X Y W U : ℂ} {r : ℝ} (hr : 0 < r) (hX : 0 < X.re) (hY : 0 < Y.re)
    (hW : 0 < W.re) (hU : 0 < U.re) (h : X * Y = r * (W * U)) :
    arg X + arg Y = arg W + arg U := by
  have a1 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hX))
  have a2 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hY))
  have a3 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hW))
  have a4 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hU))
  have h1 := arg_mul_coe_angle (Complex.ne_zero_of_re_pos hX) (Complex.ne_zero_of_re_pos hY)
  have h2 := arg_mul_coe_angle (Complex.ne_zero_of_re_pos hW) (Complex.ne_zero_of_re_pos hU)
  rw [h, arg_real_mul _ hr, h2] at h1
  apply Real.Angle.eq_of_coe_angle_eq_of_abs_sub_lt_two_pi
  · rw [Real.Angle.coe_add, Real.Angle.coe_add, h1]
  · rw [abs_lt]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

theorem Complex.ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  rintro rfl
  simp at hz

theorem norm_cay_lt_one {Z : ℂ} (hZ : 0 < Z.im) : ‖cay Z‖ < 1 := by
  have h1 := add_I_ne_zero hZ
  rw [cay, norm_div, div_lt_one (norm_pos_iff.mpr h1)]
  have hs : normSq (I * Z + 1) < normSq (Z + I) := by
    have h : normSq (Z + I) = normSq (I * Z + 1) + 4 * Z.im := by
      simp only [normSq_apply, add_re, add_im, mul_re, mul_im, I_re, I_im, one_re, one_im]
      ring
    linarith only [h, hZ]
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hs
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hs

end DifferentialGeometry.Analysis
