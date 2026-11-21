module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring

@[expose] public section

section

open Filter
open scoped Topology InnerProductSpace

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasDerivAt_deriv_norm_sq {f : ℝ → E} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    HasDerivAt (deriv (fun y => ‖f y‖ ^ 2))
      (2 * ‖deriv f x‖ ^ 2 + 2 * ⟪f x, deriv (deriv f) x⟫_ℝ) x := by
  have heq : deriv (fun y => ‖f y‖ ^ 2) =ᶠ[𝓝 x]
      fun y => 2 * ⟪f y, deriv f y⟫_ℝ := by
    filter_upwards [hf] with y hy
    exact hy.hasDerivAt.norm_sq.deriv
  have hd₀ := (hf.self_of_nhds.hasDerivAt.inner ℝ hf'.hasDerivAt).const_mul 2
  have hd := hd₀.congr_of_eventuallyEq heq
  have hvalue : 2 * ‖deriv f x‖ ^ 2 + 2 * ⟪f x, deriv (deriv f) x⟫_ℝ =
      2 * (⟪f x, deriv (deriv f) x⟫_ℝ + ⟪deriv f x, deriv f x⟫_ℝ) := by
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [hvalue]
  exact hd

theorem deriv_deriv_norm_sq {f : ℝ → E} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    deriv (deriv (fun y => ‖f y‖ ^ 2)) x =
      2 * ‖deriv f x‖ ^ 2 + 2 * ⟪f x, deriv (deriv f) x⟫_ℝ :=
  (hasDerivAt_deriv_norm_sq hf hf').deriv

end DifferentialGeometry.Analysis
end

open Filter
open scoped Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.Calculus

theorem deriv_norm_sq_sub_second_deriv_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ℝ → ℝ → E} {x t a : ℝ}
    (hx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y => u y t) y)
    (hxx : DifferentiableAt ℝ (deriv (fun y => u y t)) x)
    (ht : DifferentiableAt ℝ (fun s => u x s) t) :
    deriv (fun s => ‖u x s‖ ^ 2) t - a * deriv (deriv (fun y => ‖u y t‖ ^ 2)) x =
      2 * ⟪u x t, deriv (fun s => u x s) t - a • deriv (deriv (fun y => u y t)) x⟫_ℝ -
        2 * a * ‖deriv (fun y => u y t) x‖ ^ 2 := by
  rw [ht.hasDerivAt.norm_sq.deriv, deriv_deriv_norm_sq hx hxx,
    inner_sub_right, real_inner_smul_right]
  ring

end DifferentialGeometry.Analysis.Calculus
