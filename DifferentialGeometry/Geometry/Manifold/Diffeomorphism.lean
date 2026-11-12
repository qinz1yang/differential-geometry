module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]

theorem mfderiv_comp_symm (ψ : M ≃ₘ⟮I, J⟯ N) (f : X → N) (x : X)
    (a : TangentSpace I' x) :
    mfderiv I J ψ ((ψ.symm ∘ f) x) (mfderiv I' I (ψ.symm ∘ f) x a) = mfderiv I' J f x a := by
  by_cases hd : MDifferentiableAt I' I (ψ.symm ∘ f) x
  · have hc := mfderiv_comp x (ψ.contMDiff.mdifferentiableAt (by simp)) hd
    have hfun : (ψ : M → N) ∘ (ψ.symm ∘ f) = f := by
      funext y
      simp
    rw [hfun] at hc
    rw [hc]
    rfl
  · have hf : ¬ MDifferentiableAt I' J f x := fun h =>
      hd ((ψ.symm.contMDiff.mdifferentiableAt (by simp)).comp x h)
    rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hf]
    simp only [zero_apply, map_zero]
    rfl

end Diffeomorph
