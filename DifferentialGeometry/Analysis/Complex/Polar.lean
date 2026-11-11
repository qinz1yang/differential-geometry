module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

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
