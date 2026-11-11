module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

open scoped ContDiff
open DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mapCInfConvergence_scalar_binopOn {W : Set E} (hW : IsOpen W)
    (B : ℝ × ℝ → ℝ) (hB : ContDiff ℝ ∞ B)
    {f h : ℕ → E → ℝ} {f₀ h₀ : E → ℝ}
    (hf : MapCInfConvergenceOnCompacts W f f₀)
    (hh : MapCInfConvergenceOnCompacts W h h₀)
    (hfc : ∀ n, ContDiffOn ℝ ∞ (f n) W) (hf₀c : ContDiffOn ℝ ∞ f₀ W)
    (hhc : ∀ n, ContDiffOn ℝ ∞ (h n) W) (hh₀c : ContDiffOn ℝ ∞ h₀ W) :
    MapCInfConvergenceOnCompacts W (fun n y => B (f n y, h n y))
      (fun y => B (f₀ y, h₀ y)) := by
  exact MapCInfConvergenceOnCompacts.comp hW isOpen_univ
    (mapCInfConvergence_prodMk hW hf hh hfc hf₀c hhc hh₀c) (mapCInfConvergence_const B)
    (fun n => (hfc n).prodMk (hhc n)) (hf₀c.prodMk hh₀c)
    (fun _ => hB.contDiffOn) hB.contDiffOn (fun _ _ => Set.mem_univ _)
    (fun _ _ _ => Set.mem_univ _)

end DifferentialGeometry.Analysis.Calculus

end
