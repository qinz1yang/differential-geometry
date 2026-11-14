module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section



namespace DifferentialGeometry.Analysis.Calculus
set_option autoImplicit false

theorem separate_horizon_profiles :
    ∀ B : ℝ, 1 ≤ B → ∃ δ : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ B →
      0 < δ t ∧ δ t ≤ 1 / B := by
  intro B hB
  exact ⟨fun _ => 1 / B, fun _ _ _ => ⟨one_div_pos.mpr (by linarith), le_rfl⟩⟩

theorem no_single_profile :
    ¬ ∃ δ : ℝ → ℝ, ∀ B : ℝ, 1 ≤ B → ∀ t : ℝ, 0 ≤ t → t ≤ B →
      0 < δ t ∧ δ t ≤ 1 / B := by
  rintro ⟨δ, hδ⟩
  have hd : 0 < δ 1 := (hδ 1 le_rfl 1 zero_le_one le_rfl).1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hd
  have hB : 1 ≤ (n + 1 : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hle := (hδ (n + 1) hB 1 zero_le_one hB).2
  linarith

theorem finite_horizon_choice_does_not_supply_one_profile :
    (∀ B : ℝ, 1 ≤ B → ∃ δ : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ B →
      0 < δ t ∧ δ t ≤ 1 / B) ∧
    ¬ (∃ δ : ℝ → ℝ, ∀ B : ℝ, 1 ≤ B → ∀ t : ℝ, 0 ≤ t → t ≤ B →
      0 < δ t ∧ δ t ≤ 1 / B) :=
  ⟨separate_horizon_profiles, no_single_profile⟩

end DifferentialGeometry.Analysis.Calculus
