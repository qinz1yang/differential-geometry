module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic

@[expose] public section

open ContinuousAlternatingMap

namespace DifferentialGeometry
namespace DifferentialForm

theorem oneForm_fderiv_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    (rep : E → E [⋀^Fin 1]→L[Real] Real) (z : E)
    (hrep : DifferentiableAt Real rep z) (hzero : extDeriv rep z = 0) :
    ∀ v w : E,
      fderiv Real (fun y =>
        (ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real) (0 : Fin 1)).symm (rep y)) z v w =
        fderiv Real (fun y =>
          (ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real) (0 : Fin 1)).symm (rep y)) z w v := by
  let omega : E → E →L[Real] Real :=
    fun y => (ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real) (0 : Fin 1)).symm (rep y)
  have homega : HasFDerivAt omega
      ((ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real)
        (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap.comp
        (fderiv Real rep z)) z :=
    (ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real)
      (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp z
      hrep.hasFDerivAt
  intro v w
  have hext := congrArg (fun L : E [⋀^Fin 2]→L[Real] Real => L ![v, w]) hzero
  rw [extDeriv_apply hrep ![v, w]] at hext
  have hremove0 : (Fin.removeNth (n := 1) 0 ![v, w]) = fun _ : Fin 1 => w := by
    funext i
    fin_cases i
    rfl
  have hremove1 : (Fin.removeNth (n := 1) 1 ![v, w]) = fun _ : Fin 1 => v := by
    funext i
    fin_cases i
    rfl
  rw [Fin.sum_univ_two] at hext
  rw [hremove0, hremove1] at hext
  norm_num at hext
  have heval (u q : E) :
      fderiv Real (fun y => rep y (fun _ : Fin 1 => q)) z u =
        fderiv Real omega z u q := by
    have hfun : (fun y => rep y (fun _ : Fin 1 => q)) = fun y => omega y q := by
      funext y
      simp [omega]
    have hvalue := homega.clm_apply (hasFDerivAt_const q z)
    rw [hfun, hvalue.fderiv, homega.fderiv]
    simp
  rw [heval v w, heval w v] at hext
  exact sub_eq_zero.mp hext

end DifferentialForm
end DifferentialGeometry
