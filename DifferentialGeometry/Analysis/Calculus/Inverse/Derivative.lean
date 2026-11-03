module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

section

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace OpenPartialHomeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_comp_symm_eq_id
    (e : OpenPartialHomeomorph E F) {z : F} (hz : z ∈ e.target)
    (he : DifferentiableAt ℝ e (e.symm z)) (hi : DifferentiableAt ℝ e.symm z) :
    (fderiv ℝ e (e.symm z)).comp (fderiv ℝ e.symm z) = ContinuousLinearMap.id ℝ F := by
  have hh := (he.hasFDerivAt.comp z hi.hasFDerivAt).fderiv
  have heq : (fun w => e (e.symm w)) =ᶠ[𝓝 z] id := e.eventually_right_inverse hz
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (fun w => e (e.symm w)) z = _ at hh
  rw [hh] at hd
  exact hd.trans fderiv_id

theorem fderiv_ne_zero_of_differentiable_symm [Nontrivial F]
    (e : OpenPartialHomeomorph E F) {z : F} (hz : z ∈ e.target)
    (he : DifferentiableAt ℝ e (e.symm z)) (hi : DifferentiableAt ℝ e.symm z) :
    fderiv ℝ e (e.symm z) ≠ 0 := by
  intro hzero
  have hh := e.fderiv_comp_symm_eq_id hz he hi
  rw [hzero, ContinuousLinearMap.zero_comp] at hh
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hc := congrArg (fun L : F →L[ℝ] F => L v) hh
  exact hv hc.symm

end OpenPartialHomeomorph

namespace HasFDerivAt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {g : F → E} {f' : E →L[ℝ] F} {g' : F →L[ℝ] E} {x : E}

theorem injective_of_leftInverse (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) : Function.Injective f' := by
  have hcomp : HasFDerivAt (g ∘ f) (g'.comp f') x := HasFDerivAt.comp x hg hf
  have hid : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq h
  have hderiv : g'.comp f' = ContinuousLinearMap.id ℝ E := hcomp.unique hid
  intro u v huv
  have h1 := congrArg (fun L : E →L[ℝ] E => L u) hderiv
  have h2 := congrArg (fun L : E →L[ℝ] E => L v) hderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  calc
    u = g' (f' u) := h1.symm
    _ = g' (f' v) := by rw [huv]
    _ = v := h2

end HasFDerivAt

end

end
