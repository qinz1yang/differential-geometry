module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem HasDerivAt.sub_div_one_sub_mul {d : ℝ → ℝ} {d' τ : ℝ} (hd : HasDerivAt d d' 0)
    (hden : 1 - d 0 * τ ≠ 0) :
    HasDerivAt (fun t => (d t - τ) / (1 - d t * τ))
      ((1 - τ ^ 2) / (1 - d 0 * τ) ^ 2 * d') 0 := by
  have h := (hd.sub_const τ).div ((hd.mul_const τ).const_sub 1) hden
  refine h.congr_deriv ?_
  field_simp
  ring

end DifferentialGeometry.Analysis
