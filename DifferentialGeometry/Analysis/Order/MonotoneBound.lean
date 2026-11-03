module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Order

theorem inv_sq_le_of_antitoneOn_of_ratio {ρ : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {σ τ Λ : ℝ} (hσ : 0 ≤ σ) (hΛ : 1 ≤ Λ)
    (hleft : ∀ t, 0 ≤ t → t ≤ σ → ρ σ ≤ ρ t)
    (hright : ∀ t, σ ≤ t → t ≤ σ + τ → ρ σ ≤ Λ * ρ t) :
    ∀ t, 0 ≤ t → t ≤ σ + τ → (ρ t ^ 2)⁻¹ ≤ Λ ^ 2 * (ρ σ ^ 2)⁻¹ := by
  intro t ht0 htT
  have hs2 : 0 < ρ σ ^ 2 := pow_pos (hpos σ hσ) 2
  have ht2 : 0 < ρ t ^ 2 := pow_pos (hpos t ht0) 2
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have hinv0 : 0 ≤ (ρ σ ^ 2)⁻¹ := (inv_pos.mpr hs2).le
  rcases le_or_gt t σ with hts | hst
  · have hle : (ρ t ^ 2)⁻¹ ≤ (ρ σ ^ 2)⁻¹ :=
      inv_anti₀ hs2 (pow_le_pow_left₀ (hpos σ hσ).le (hleft t ht0 hts) 2)
    calc (ρ t ^ 2)⁻¹ ≤ (ρ σ ^ 2)⁻¹ := hle
      _ = 1 * (ρ σ ^ 2)⁻¹ := (one_mul _).symm
      _ ≤ Λ ^ 2 * (ρ σ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hΛ2 hinv0
  · have hr : ρ σ ≤ Λ * ρ t := hright t hst.le htT
    have hsq : ρ σ ^ 2 ≤ Λ ^ 2 * ρ t ^ 2 := by
      have := pow_le_pow_left₀ (hpos σ hσ).le hr 2
      rwa [mul_pow] at this
    have hΛpos : 0 < Λ ^ 2 := zero_lt_one.trans_le hΛ2
    have key : (ρ t ^ 2)⁻¹ = Λ ^ 2 * (Λ ^ 2 * ρ t ^ 2)⁻¹ := by
      field_simp
    calc (ρ t ^ 2)⁻¹ = Λ ^ 2 * (Λ ^ 2 * ρ t ^ 2)⁻¹ := key
      _ ≤ Λ ^ 2 * (ρ σ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hs2 hsq) hΛpos.le

end DifferentialGeometry.Analysis.Order
