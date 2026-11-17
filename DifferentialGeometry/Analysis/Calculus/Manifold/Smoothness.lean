module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

set_option autoImplicit false

open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem contDiffAt_of_mem_image {M H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : Set H) (g : M → H) (B : Set M) (Ψ : H → F)
    (hV : ∀ w ∈ V, ∃ p ∈ B, g p = w) (hΨ : ∀ p ∈ B, ContDiffAt ℝ ∞ Ψ (g p)) :
    ∀ w ∈ V, ContDiffAt ℝ ∞ Ψ w := by
  intro w hw
  obtain ⟨p, hp, rfl⟩ := hV w hw
  exact hΨ p hp

end DifferentialGeometry.Analysis
