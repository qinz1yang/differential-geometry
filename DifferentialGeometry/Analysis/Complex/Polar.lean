module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

theorem eq_polar_of_re_pos {a b r : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hn : a ^ 2 + b ^ 2 = r ^ 2) :
    (⟨a, b⟩ : ℂ) = (r : ℂ) * Complex.exp (Complex.I * (Real.arctan (b / a) : ℂ)) := by
  have hs : Real.sqrt (1 + (b / a) ^ 2) = r / a := by
    rw [show 1 + (b / a) ^ 2 = (r / a) ^ 2 by field_simp; linarith]
    exact Real.sqrt_sq (by positivity)
  apply Complex.ext
  · simp [Complex.exp_re, Real.cos_arctan, hs]
    field_simp
  · simp [Complex.exp_im, Real.sin_arctan, hs]
    field_simp

end DifferentialGeometry.Analysis

namespace Complex

theorem polar_of_norm_sub (u c : ℂ) {S : ℝ} (hc : c.im = 0) (h : ‖u - c‖ = S) :
    (u.re - c.re) ^ 2 + u.im ^ 2 = S ^ 2 := by
  rw [← h, Complex.sq_norm, Complex.normSq_apply]
  simp [hc]
  ring

theorem eq_of_polar {u : ℂ} {c S θ : ℝ}
    (h : (⟨u.re - c, u.im⟩ : ℂ) = (S : ℂ) * exp ((θ : ℂ) * I)) :
    u = c + (S : ℂ) * exp ((θ : ℂ) * I) := by
  rw [← h]
  apply Complex.ext <;> simp

theorem eq_of_polar_add {u : ℂ} {c S θ : ℝ}
    (h : (⟨u.re + c, u.im⟩ : ℂ) = (S : ℂ) * exp ((θ : ℂ) * I)) :
    u = ((-c : ℝ) : ℂ) + (S : ℂ) * exp ((θ : ℂ) * I) := by
  rw [← h]
  apply Complex.ext <;> simp

theorem eq_of_polar_zero {u : ℂ} {S θ : ℝ}
    (h : (⟨u.re, u.im⟩ : ℂ) = (S : ℂ) * exp ((θ : ℂ) * I)) :
    u = ((0 : ℝ) : ℂ) + (S : ℂ) * exp ((θ : ℂ) * I) := by
  rw [← h]
  apply Complex.ext <;> simp

theorem two_mul_ofReal_mul_I (θ : ℝ) : 2 * (θ : ℂ) * I = ((2 * θ : ℝ) : ℂ) * I := by
  push_cast
  ring

theorem norm_real_add_polar (c S Θ : ℝ) (hS : 0 ≤ S) :
    ‖((c : ℝ) : ℂ) + (S : ℂ) * exp ((Θ : ℂ) * I) - (c : ℂ)‖ = S := by
  rw [add_sub_cancel_left, norm_mul, _root_.Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hS]

theorem conj_polar (c S Θ : ℝ) :
    conj ((c : ℂ) + (S : ℂ) * exp ((Θ : ℂ) * I)) =
      (c : ℂ) + (S : ℂ) * exp (((-Θ : ℝ) : ℂ) * I) := by
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 3
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

end Complex

open Complex

namespace DifferentialGeometry.Analysis.Complex

theorem conj_eq_norm_mul_exp_neg {w : ℂ} {β : ℝ} (hw : w = ‖w‖ * exp ((β : ℂ) * I)) :
    conj w = ‖conj w‖ * exp (((-β : ℝ) : ℂ) * I) := by
  rw [norm_conj]
  conv_lhs => rw [hw]
  rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I]
  push_cast
  ring_nf

theorem exp_mul_conj_eq_norm_mul_exp {w : ℂ} {β : ℝ}
    (hw : w = ‖w‖ * exp ((β : ℂ) * I)) (t : ℝ) :
    exp ((t : ℂ) * I) * conj w =
      ‖exp ((t : ℂ) * I) * conj w‖ * exp (((t - β : ℝ) : ℂ) * I) := by
  have hc := conj_eq_norm_mul_exp_neg hw
  rw [norm_conj] at hc
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_conj]
  conv_lhs => rw [hc]
  rw [mul_left_comm, ← exp_add]
  push_cast
  ring_nf

theorem exp_mul_eq_norm_mul_exp_arg_add (η : ℂ) (t : ℝ) :
    exp ((t : ℂ) * I) * η = ‖exp ((t : ℂ) * I) * η‖ * exp (((arg η + t : ℝ) : ℂ) * I) := by
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  conv_lhs => rw [← norm_mul_exp_arg_mul_I η]
  push_cast
  rw [add_mul, exp_add]
  ring

end DifferentialGeometry.Analysis.Complex
