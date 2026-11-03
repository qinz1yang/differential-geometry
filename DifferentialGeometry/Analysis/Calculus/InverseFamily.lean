module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Analysis.Calculus

theorem contDiffOn_map_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E → (E →L[ℝ] E →L[ℝ] ℝ)} {s : Set E}
    (hA : ContDiffOn ℝ ∞ A s) (h : ∀ y ∈ s, (A y).IsInvertible) :
    ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.inverse (A y)) s := by
  intro x hx
  exact (h x hx).contDiffAt_map_inverse.contDiffWithinAt.comp x (hA x hx)
    (fun y _ => Set.mem_univ (A y))

end DifferentialGeometry.Analysis.Calculus
