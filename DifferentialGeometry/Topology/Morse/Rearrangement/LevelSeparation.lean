module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace DifferentialGeometry.Topology

theorem exists_levels_separating_morseIndex {ι : Type*} [Finite ι]
    (k : ι → ℕ) (f : ι → ℝ) {G a b : ℝ} (hG : 0 < G)
    (hgap : ∀ r s, k r < k s → f r + 16 * G < f s)
    (hab : ∀ r, a + 16 * G < f r ∧ f r + 16 * G < b) :
    ∃ v₀ u₁ w₂ : ℝ,
      (∀ r, k r = 0 → f r ≤ v₀) ∧
      (∀ r, 1 ≤ k r → v₀ + 16 * G < f r) ∧
      (∀ r, 1 ≤ k r → u₁ ≤ f r) ∧
      v₀ + 16 * G < u₁ ∧
      (∀ r, 2 ≤ k r → w₂ ≤ f r) ∧
      (∀ r, k r ≤ 1 → f r + 16 * G < w₂) ∧
      w₂ ≤ b := by
  classical
  obtain ⟨v₀, hv₀le, hv₀lt⟩ :
      ∃ v₀ : ℝ, (∀ r, k r = 0 → f r ≤ v₀) ∧
        (∀ r, 1 ≤ k r → v₀ + 16 * G < f r) := by
    by_cases h0 : ∃ r, k r = 0
    · let S₀ := (@Finset.univ ι (Fintype.ofFinite ι)).filter fun r => k r = 0
      have hS₀ : S₀.Nonempty := by
        obtain ⟨r₀, hr₀⟩ := h0
        exact ⟨r₀, by simp [S₀, hr₀]⟩
      obtain ⟨r₀, hr₀S, hr₀max⟩ := Finset.exists_max_image S₀ f hS₀
      refine ⟨f r₀, ?_, ?_⟩
      · intro r hr
        exact hr₀max r (by simp [S₀, hr])
      · intro r hr
        have hr₀k : k r₀ = 0 := (Finset.mem_filter.mp hr₀S).2
        exact hgap r₀ r (by omega)
    · refine ⟨a, ?_, ?_⟩
      · intro r hr
        exact absurd ⟨r, hr⟩ h0
      · intro r hr
        exact (hab r).1
  obtain ⟨u₁, hu₁le, hv₀u₁⟩ :
      ∃ u₁ : ℝ, (∀ r, 1 ≤ k r → u₁ ≤ f r) ∧ v₀ + 16 * G < u₁ := by
    by_cases h1 : ∃ r, 1 ≤ k r
    · let S₁ := (@Finset.univ ι (Fintype.ofFinite ι)).filter fun r => 1 ≤ k r
      have hS₁ : S₁.Nonempty := by
        obtain ⟨r₁, hr₁⟩ := h1
        exact ⟨r₁, by simp [S₁, hr₁]⟩
      obtain ⟨r₁, hr₁S, hr₁min⟩ := Finset.exists_min_image S₁ f hS₁
      refine ⟨f r₁, ?_, ?_⟩
      · intro r hr
        exact hr₁min r (by simp [S₁, hr])
      · have hr₁k : 1 ≤ k r₁ := (Finset.mem_filter.mp hr₁S).2
        exact hv₀lt r₁ hr₁k
    · refine ⟨v₀ + 16 * G + 1, ?_, by linarith⟩
      · intro r hr
        exact absurd ⟨r, hr⟩ h1
  obtain ⟨w₂, hw₂le, hw₂gt, hw₂b⟩ :
      ∃ w₂ : ℝ, (∀ r, 2 ≤ k r → w₂ ≤ f r) ∧
        (∀ r, k r ≤ 1 → f r + 16 * G < w₂) ∧ w₂ ≤ b := by
    by_cases h2 : ∃ r, 2 ≤ k r
    · let S₂ := (@Finset.univ ι (Fintype.ofFinite ι)).filter fun r => 2 ≤ k r
      have hS₂ : S₂.Nonempty := by
        obtain ⟨r₂, hr₂⟩ := h2
        exact ⟨r₂, by simp [S₂, hr₂]⟩
      obtain ⟨r₂, hr₂S, hr₂min⟩ := Finset.exists_min_image S₂ f hS₂
      refine ⟨f r₂, ?_, ?_, ?_⟩
      · intro r hr
        exact hr₂min r (by simp [S₂, hr])
      · intro r hr
        have hr₂k : 2 ≤ k r₂ := (Finset.mem_filter.mp hr₂S).2
        exact hgap r r₂ (by omega)
      · have hr₂b := (hab r₂).2
        nlinarith
    · refine ⟨b, ?_, ?_, le_rfl⟩
      · intro r hr
        exact absurd ⟨r, hr⟩ h2
      · intro r hr
        exact (hab r).2
  exact ⟨v₀, u₁, w₂, hv₀le, hv₀lt, hu₁le, hv₀u₁, hw₂le, hw₂gt, hw₂b⟩

end DifferentialGeometry.Topology
