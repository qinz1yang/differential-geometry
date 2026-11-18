module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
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

end DifferentialGeometry.Analysis
