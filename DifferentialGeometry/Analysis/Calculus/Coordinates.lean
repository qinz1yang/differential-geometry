module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

open scoped ContDiff

namespace ContDiffOn

theorem clm_fderiv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {u : E → F} (hu : ContDiffOn ℝ ∞ u U) (hU : IsOpen U)
    (L : (E →L[ℝ] F) →L[ℝ] G) :
    ContDiffOn ℝ ∞ (fun x => L (fderiv ℝ u x)) U := by
  have hf : ContDiffOn ℝ ∞ (fun x => fderiv ℝ u x) U :=
    hu.fderiv_of_isOpen hU (by simp)
  exact ContDiff.comp_contDiffOn (ContinuousLinearMap.contDiff L) hf

end ContDiffOn
