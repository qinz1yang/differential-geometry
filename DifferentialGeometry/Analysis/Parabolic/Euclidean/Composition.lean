import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import DifferentialGeometry.Analysis.Calculus.Composition.SecondOrder

open scoped ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem parabolic_comp_eq
    {u : ℝ → ℝ → E} {Φ : E → F} {x t a : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (u x t))
    (hx : ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : DifferentiableAt ℝ (fun s => u x s) t) :
    deriv (fun s => Φ (u x s)) t - a • deriv (deriv (fun y => Φ (u y t))) x =
      fderiv ℝ Φ (u x t)
        (deriv (fun s => u x s) t - a • deriv (deriv (fun y => u y t)) x) -
      a • fderiv ℝ (fderiv ℝ Φ) (u x t)
        (deriv (fun y => u y t) x) (deriv (fun y => u y t) x) :=
  _root_.DifferentialGeometry.Analysis.Calculus.deriv_comp_sub_second_deriv_eq
    hΦ hx ht

end DifferentialGeometry.Analysis.Parabolic

open scoped ContDiff
namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normal_defect_parabolic_residual
    {u : ℝ → ℝ → E} {P : E → E} {a : ℝ} {x t : ℝ}
    (hP : ContDiffAt ℝ 2 P (u x t))
    (hx : ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : DifferentiableAt ℝ (fun s => u x s) t)
    :
    deriv (fun s => (u x s - P (u x s))) t -
        a • deriv (deriv (fun y => u y t - P (u y t))) x =
      (deriv (fun s => u x s) t -
        a • deriv (deriv (fun y => u y t)) x) -
      (fderiv ℝ P (u x t))
        (deriv (fun s => u x s) t -
          a • deriv (deriv (fun y => u y t)) x) +
      a • (fderiv ℝ (fderiv ℝ P) (u x t))
        (deriv (fun y => u y t) x) (deriv (fun y => u y t) x) := by
  have h := _root_.DifferentialGeometry.Analysis.Calculus.deriv_comp_sub_second_deriv_eq
    (u := u) (Φ := fun y => y - P y) (x := x) (t := t) (a := a)
    (contDiffAt_id.sub hP) hx ht
  have hP1 : DifferentiableAt ℝ (fderiv ℝ P) (u x t) :=
    (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfirst : ∀ z, fderiv ℝ (fun y => y - P y) (u x t) z =
      z - fderiv ℝ P (u x t) z := by
    intro z
    change fderiv ℝ (id - P) (u x t) z = _
    rw [fderiv_sub differentiableAt_id (hP.differentiableAt (by norm_num)),
      fderiv_id]
    rfl
  have hev : fderiv ℝ (fun y => y - P y) =ᶠ[nhds (u x t)]
      fun y => ContinuousLinearMap.id ℝ E - fderiv ℝ P y := by
    filter_upwards [hP.eventually (by norm_num)] with y hy
    change fderiv ℝ (id - P) y = _
    rw [fderiv_sub differentiableAt_id (hy.differentiableAt (by norm_num)),
      fderiv_id]
  have hsecond : fderiv ℝ (fderiv ℝ (fun y => y - P y)) (u x t) =
      - fderiv ℝ (fderiv ℝ P) (u x t) := by
    rw [hev.fderiv_eq]
    change fderiv ℝ ((fun _ : E => ContinuousLinearMap.id ℝ E) - fderiv ℝ P) (u x t) = _
    rw [fderiv_sub (differentiableAt_const _) hP1,
      show (fun x : E => ContinuousLinearMap.id ℝ E) =
        Function.const E (ContinuousLinearMap.id ℝ E) from rfl,
      fderiv_const]
    simp
  rw [h, hfirst, hsecond]
  simp only [neg_apply]
  module

end DifferentialGeometry.Analysis.Parabolic
