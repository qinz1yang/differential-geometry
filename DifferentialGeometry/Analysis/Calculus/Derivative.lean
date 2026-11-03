module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace HasDerivWithinAt

theorem of_components {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} (b : Module.Basis ι ℝ V)
    {A : ℝ → V} {A' : V} {J : Set ℝ} {t : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun s => b.coord i (A s)) (b.coord i A') J t) :
    HasDerivWithinAt A A' J t := by
  classical
  let fin : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  let e : V ≃L[ℝ] (ι → ℝ) :=
    letI : Finite ι := @Finite.of_fintype ι fin
    b.equivFun.toContinuousLinearEquiv
  have hpi : HasDerivWithinAt (fun s => e (A s)) (e A') J t := by
    rw [hasDerivWithinAt_pi]
    intro i
    simpa [e, Module.Basis.equivFun_apply, Module.Basis.coord_apply] using h i
  have hl : HasFDerivAt (fun y => e.symm y) (e.symm : (ι → ℝ) →L[ℝ] V) (e (A t)) :=
    ContinuousLinearEquiv.hasFDerivAt e.symm
  have h' : HasDerivWithinAt (fun s => e.symm (e (A s))) (e.symm (e A')) J t :=
    HasFDerivAt.comp_hasDerivWithinAt (f := fun s => e (A s)) (f' := e A')
      (s := J) (x := t) hl hpi
  simpa [e, Function.comp_def] using h'

end HasDerivWithinAt
