module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem hasDerivAt_arctan_div {R I : ℝ → ℝ} {R' I' t : ℝ} (hR : HasDerivAt R R' t)
    (hI : HasDerivAt I I' t) (hR0 : R t ≠ 0) :
    HasDerivAt (fun s => Real.arctan (I s / R s))
      ((R t * I' - I t * R') / (R t ^ 2 + I t ^ 2)) t := by
  have h := (hI.div hR hR0).arctan
  simp only [Pi.div_apply] at h
  convert h using 1
  field_simp

theorem arctan_div_deriv_eq {R I : ℝ → ℝ} {R' I' t K : ℝ} (hR : HasDerivAt R R' t)
    (hI : HasDerivAt I I' t) (hK : ∀ s, R s ^ 2 + I s ^ 2 = K) (hI0 : I t ≠ 0) :
    (R t * I' - I t * R') / (R t ^ 2 + I t ^ 2) = -R' / I t := by
  have hd : HasDerivAt (fun s => R s ^ 2 + I s ^ 2) (2 * R t * R' + 2 * I t * I') t := by
    convert (hR.pow 2).add (hI.pow 2) using 1
    simp
  have hc : HasDerivAt (fun s => R s ^ 2 + I s ^ 2) 0 t := by
    have : (fun s => R s ^ 2 + I s ^ 2) = Function.const ℝ K := funext hK
    rw [this]
    exact hasDerivAt_const t K
  have h0 := hd.unique hc
  have hpos : R t ^ 2 + I t ^ 2 ≠ 0 :=
    (lt_of_lt_of_le (sq_pos_of_ne_zero hI0) (le_add_of_nonneg_left (sq_nonneg _))).ne'
  rw [div_eq_div_iff hpos hI0]
  linear_combination (R t / 2) * h0

end DifferentialGeometry.Analysis
