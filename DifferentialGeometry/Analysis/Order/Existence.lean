module

public import Mathlib.Basic.Real.Basic

@[expose] public section


noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_buffer_le {P : ℝ → Prop} (hP : ∀ θ θ', 0 < θ' → θ' ≤ θ → P θ → P θ')
    (h : ∃ θ, 0 < θ ∧ P θ) {θa : ℝ} (hθa : 0 < θa) : ∃ θ, 0 < θ ∧ θ ≤ θa ∧ P θ := by
  obtain ⟨θ, hθ, hPθ⟩ := h
  exact ⟨min θ θa, lt_min hθ hθa, min_le_right _ _,
    hP θ _ (lt_min hθ hθa) (min_le_left _ _) hPθ⟩

end DifferentialGeometry.Analysis
