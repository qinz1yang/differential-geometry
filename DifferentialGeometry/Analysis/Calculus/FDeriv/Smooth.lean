module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffOn_prod_fderiv {U : Set E} (hU : IsOpen U) {φ : E → F}
    (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (fun z : E × E => (φ z.1, fderiv ℝ φ z.1 z.2)) (U ×ˢ Set.univ) := by
  have hmaps : Set.MapsTo (Prod.fst : E × E → E) (U ×ˢ Set.univ) U := fun z hz => hz.1
  exact (hφ.comp contDiffOn_fst hmaps).prodMk
    (((hφ.fderiv_of_isOpen hU (by simp)).comp contDiffOn_fst hmaps).clm_apply
      contDiffOn_snd)

end Calculus
end Analysis
end DifferentialGeometry
