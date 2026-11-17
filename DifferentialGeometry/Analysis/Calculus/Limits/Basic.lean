module

public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem exists_pointwise_bound_not_uniform :
    ∃ P : ℕ → ℝ → Prop, (∀ i C C', C ≤ C' → P i C → P i C') ∧
      (∀ i : ℕ, ∃ C : ℝ, P i C) ∧ ¬ ∃ K : ℝ, ∀ i : ℕ, P i K := by
  refine ⟨fun i C => (i : ℝ) ≤ C, fun i C C' hle hC => le_trans hC hle,
    fun i => ⟨(i : ℝ), le_rfl⟩, ?_⟩
  rintro ⟨K, hK⟩
  obtain ⟨n, hn⟩ := exists_nat_gt K
  exact not_le.mpr hn (hK n)

end DifferentialGeometry.Analysis
