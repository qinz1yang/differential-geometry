module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.GroupWithZero.Basic

@[expose] public section

section ExistenceBody


noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_buffer_le {P : ℝ → Prop} (hP : ∀ θ θ', 0 < θ' → θ' ≤ θ → P θ → P θ')
    (h : ∃ θ, 0 < θ ∧ P θ) {θa : ℝ} (hθa : 0 < θa) : ∃ θ, 0 < θ ∧ θ ≤ θa ∧ P θ := by
  obtain ⟨θ, hθ, hPθ⟩ := h
  exact ⟨min θ θa, lt_min hθ hθa, min_le_right _ _,
    hP θ _ (lt_min hθ hθa) (min_le_left _ _) hPθ⟩

end DifferentialGeometry.Analysis
end
end ExistenceBody

section StableLevelBody



set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Order

theorem exists_stable_level_of_antitone (k : ℕ → ℕ) (hk : Antitone k) :
    ∃ m ≤ k 0, k (m + 1) = k m := by
  by_contra h
  push Not at h
  have hstep : ∀ m ≤ k 0, k (m + 1) < k m := fun m hm =>
    lt_of_le_of_ne (hk (Nat.le_succ m)) (h m hm)
  have hdec : ∀ m ≤ k 0 + 1, k m + m ≤ k 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstep m (by omega)
      omega
  have := hdec (k 0 + 1) le_rfl
  omega

theorem stable_level_pow_le (k : ℕ → ℕ) (hk : Antitone k) {lam : ℝ} (hlam : 1 ≤ lam) :
    ∃ m, k (m + 1) = k m ∧ lam ^ m ≤ lam ^ k 0 := by
  obtain ⟨m, hm, hkm⟩ := exists_stable_level_of_antitone k hk
  exact ⟨m, hkm, pow_le_pow_right₀ hlam hm⟩

end DifferentialGeometry.Analysis.Order
end StableLevelBody

namespace DifferentialGeometry.Analysis

theorem not_exists_pos_le_zero : ¬ (∃ r : ℝ, 0 < r ∧ r ≤ (0 : ℝ)) := by
  exact fun ⟨r, hr, hr0⟩ => absurd hr0 (not_le.mpr hr)

end DifferentialGeometry.Analysis
