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
  have : 0 < ρ t ^ 2 := pow_pos (hpos t ht0) 2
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

theorem abs_increment_lt_of_affine {c a ux uy vx vy v0 E : ℝ}
    (hx : |c * vx - a * ux - c * v0| < E) (hy : |c * vy - a * uy - c * v0| < E) :
    |c * (vx - vy) - a * (ux - uy)| < 2 * E := by
  have hsplit : c * (vx - vy) - a * (ux - uy) =
      (c * vx - a * ux - c * v0) - (c * vy - a * uy - c * v0) := by ring
  rw [hsplit]
  calc _ ≤ |c * vx - a * ux - c * v0| + |c * vy - a * uy - c * v0| := abs_sub _ _
    _ < E + E := add_lt_add hx hy
    _ = 2 * E := by ring

theorem mul_mul_le_mul_mul {k k' L ρ : ℝ} (hk : k ≤ k') (hL : 0 ≤ L) (hρ : 0 ≤ ρ) :
    k * L * ρ ≤ k' * L * ρ :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hL) hρ

theorem mul_le_div_of_mul_le_one {L σ k : ℝ} (hL : 0 ≤ L) (hσ : 0 < σ) (hσk : σ * k ≤ 1) :
    k * L ≤ L / σ := by
  rw [le_div_iff₀ hσ]
  calc k * L * σ = (σ * k) * L := by ring
    _ ≤ 1 * L := mul_le_mul_of_nonneg_right hσk hL
    _ = L := one_mul L

theorem abs_sub_lt_of_inv_mul_sub_div_lt {A U r σ : ℝ} (hr : 0 < r)
    (h : |r⁻¹ * A - U / r| < σ) :
    |A - U| < σ * r := by
  have he : r⁻¹ * A - U / r = (A - U) / r := by field_simp
  rw [he, abs_div, abs_of_pos hr, div_lt_iff₀ hr] at h
  exact h

theorem inv_two_mul_le_of_le {Ω x y : ℝ} (hΩ : 0 < Ω) (h : x ≤ 2 * Ω * y) :
    1 / (2 * Ω) * x ≤ y := by
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

theorem lt_div_of_le_div_two_mul {x c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : x ≤ c / (2 * d)) :
    x < c / d := by
  refine h.trans_lt ?_
  rw [div_lt_div_iff_of_pos_left hc (by positivity) hd]
  linarith

theorem lt_inv_of_le_one_div {b Δ : ℝ} (hb : 0 < b) (hΔ : 0 < Δ) (h : b ≤ 1 / (200 * Δ)) :
    100 * Δ < b⁻¹ := by
  have h' : 200 * Δ ≤ b⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hb]
    rwa [one_div] at h
  linarith

theorem four_mul_mul_lt_of_le_div {τ Δ β₂ : ℝ} (hΔ : 0 < Δ) (hβ₂ : 0 < β₂)
    (hτ : τ ≤ β₂ / (8 * Δ)) : 4 * τ * Δ < β₂ := by
  have h := (le_div_iff₀ (by positivity)).mp hτ
  nlinarith only [h, hβ₂]

theorem lt_of_le_half {x c : ℝ} (hc : 0 < c) (h : x ≤ c / 2) : x < c := by linarith

end DifferentialGeometry.Analysis.Order
