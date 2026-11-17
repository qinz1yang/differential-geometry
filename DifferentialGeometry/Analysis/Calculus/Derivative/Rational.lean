module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem hasDerivAt_div_sub_sq (A k b : ℝ) {ρ : ℝ} (h : A ^ 2 - (b + k * ρ) ^ 2 ≠ 0) :
    HasDerivAt (fun x => A / (A ^ 2 - (b + k * x) ^ 2))
      (2 * A * (b + k * ρ) * k / (A ^ 2 - (b + k * ρ) ^ 2) ^ 2) ρ := by
  have hg : HasDerivAt (fun x => A ^ 2 - (b + k * x) ^ 2) (-(2 * (b + k * ρ) * k)) ρ := by
    have h1 := (((hasDerivAt_id ρ).const_mul k).const_add b).pow 2
    have h2 := h1.const_sub (A ^ 2)
    exact h2.congr_deriv (by simp only [id]; push_cast; ring)
  have h3 := (hasDerivAt_const ρ A).div hg h
  convert h3 using 1
  ring

theorem hasDerivAt_linear_div_sub_sq (A k b σ : ℝ) {ρ : ℝ}
    (h : σ * ((b + k * ρ) ^ 2 - A ^ 2) ≠ 0) :
    HasDerivAt (fun x => (b + k * x) / (σ * ((b + k * x) ^ 2 - A ^ 2)))
      ((k * (σ * ((b + k * ρ) ^ 2 - A ^ 2)) - (b + k * ρ) * (σ * (2 * (b + k * ρ) * k))) /
        (σ * ((b + k * ρ) ^ 2 - A ^ 2)) ^ 2) ρ := by
  have hn : HasDerivAt (fun x => b + k * x) k ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul k).const_add b
  have hd : HasDerivAt (fun x => σ * ((b + k * x) ^ 2 - A ^ 2)) (σ * (2 * (b + k * ρ) * k)) ρ := by
    have h1 := ((hn.pow 2).sub_const (A ^ 2)).const_mul σ
    exact h1.congr_deriv (by push_cast; ring)
  exact hn.div hd h

end DifferentialGeometry.Analysis
