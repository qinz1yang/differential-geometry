module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

open scoped ContDiff

namespace DifferentialGeometry.Analysis.Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem deriv_comp_sub_second_deriv_eq
    {u : ℝ → ℝ → E} {Φ : E → F} {x t a : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (u x t))
    (hx : ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : DifferentiableAt ℝ (fun s => u x s) t) :
    deriv (fun s => Φ (u x s)) t - a • deriv (deriv (fun y => Φ (u y t))) x =
      fderiv ℝ Φ (u x t)
        (deriv (fun s => u x s) t - a • deriv (deriv (fun y => u y t)) x) -
      a • fderiv ℝ (fderiv ℝ Φ) (u x t)
        (deriv (fun y => u y t) x) (deriv (fun y => u y t) x) := by
  have hc := iteratedDeriv_vcomp_two (f := fun y => u y t) (x := x) hΦ hx
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply,
    Function.iterate_zero_apply, iteratedFDeriv_two_apply] at hc
  have hd := ((hΦ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ht.hasDerivAt).deriv
  change deriv (Φ ∘ fun s => u x s) t = _ at hd
  change deriv (Φ ∘ fun s => u x s) t - a • deriv (deriv (Φ ∘ fun y => u y t)) x = _
  rw [hd, hc, map_sub, map_smul, smul_add]
  abel

end DifferentialGeometry.Analysis.Calculus
