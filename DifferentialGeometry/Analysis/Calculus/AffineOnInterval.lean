module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Calculus

theorem eq_affine_of_deriv2_eq_zero_on_Ioo (F : ℝ → ℝ) (d T : ℝ)
    (hT : 0 ≤ T) (hF : ContDiff ℝ ∞ F) (hd0 : deriv F 0 = d)
    (hzero : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), deriv (deriv F) t = 0) :
    F T = F 0 + T * d := by
  let G : ℝ → ℝ := fun t => F 0 + t * d
  have hD : Differentiable ℝ (deriv F) :=
    (contDiff_infty_iff_deriv.mp hF).2.differentiable (by simp)
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hder : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), deriv F t = deriv F 0 := by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero
      (convex_Ioo (-1 : ℝ) (T + 1)).isPreconnected hD.differentiableOn hzero ht h0
  have hGd (t : ℝ) : HasDerivAt G d t := by
    convert! ((hasDerivAt_id t).mul_const d).const_add (F 0) using 1
    simp only [one_mul]
  have hG : Differentiable ℝ G := fun t => (hGd t).differentiableAt
  have hEq : EqOn F G (Ioo (-1 : ℝ) (T + 1)) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-1 : ℝ) (T + 1)).isPreconnected
      (contDiff_infty_iff_deriv.mp hF).1.differentiableOn hG.differentiableOn
      (fun t ht => by rw [hder t ht, hd0, (hGd t).deriv]) h0
      (by simp only [G, zero_mul, add_zero])
  exact hEq ⟨by linarith, by linarith⟩

end DifferentialGeometry.Analysis.Calculus
