module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem half_mul_le_of_le_sub_of_sq_le {c σ t τ n ρ : ℝ} (hc : 0 < c)
    (hage : c * t - τ ≤ n ^ 2) (hn : n ^ 2 ≤ ρ ^ 2) (h4 : 4 * ρ ^ 2 ≤ c * σ)
    (ht : 3 / 4 * σ < t) (hτ : τ / c ≤ σ) : c * σ / 2 ≤ τ ∧ τ ≤ c * σ := by
  have h1 := mul_lt_mul_of_pos_left ht hc
  rw [div_le_iff₀ hc] at hτ
  constructor
  · linarith only [h1, hage, hn, h4]
  · linarith only [hτ]

theorem le_inv_of_mul_le_one {x y : ℝ} (hy : 0 < y) (h : x * y ≤ 1) : x ≤ y⁻¹ := by
  calc x = x * y * y⁻¹ := by field_simp
    _ ≤ 1 * y⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.2 hy.le)
    _ = y⁻¹ := one_mul _

theorem le_mul_of_inv_le_of_mul_le {Cb M Qs s : ℝ} (hCb : 0 < Cb) (hM : Cb⁻¹ ≤ M)
    (hQs : 0 ≤ Qs) (h : M * Qs ≤ s) : Qs ≤ Cb * s := by
  have h1 : Cb⁻¹ * Qs ≤ s := (mul_le_mul_of_nonneg_right hM hQs).trans h
  have h2 := mul_le_mul_of_nonneg_left h1 hCb.le
  rwa [← mul_assoc, mul_inv_cancel₀ hCb.ne', one_mul] at h2

theorem mul_le_of_mul_lt_of_le_mul {a sp r acc c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h1 : a * r < acc)
    (hsp : sp ≤ r * c) : a * sp ≤ acc * c := by
  calc a * sp ≤ a * (r * c) := mul_le_mul_of_nonneg_left hsp ha
    _ = (a * r) * c := by ring
    _ ≤ acc * c := mul_le_mul_of_nonneg_right h1.le hc

theorem sq_le_div_of_le_div_of_le {ρ R c N : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hN : 0 < N)
    (hsel : R ≤ c / ρ ^ 2) (hNR : N ≤ R) : ρ ^ 2 ≤ c / N := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1 : R * ρ ^ 2 ≤ c := (le_div_iff₀ hρ2).mp hsel
  have hc : 0 ≤ c := le_trans (by positivity) h1
  have h2 : ρ ^ 2 ≤ c / R := by
    rw [le_div_iff₀ hR]
    linarith
  exact h2.trans (div_le_div_of_nonneg_left hc hN hNR)

theorem mul_le_mul_max_div {Cg Rn X : ℝ} (hCg : 0 < Cg) :
    Cg * Rn ≤ Cg * (max (Cg * Rn) X / Cg) := by
  rw [mul_div_cancel₀ _ hCg.ne']
  exact le_max_left _ _

theorem le_max_mul_div {Cg Rn X : ℝ} (hCg : 0 < Cg) :
    Rn ≤ max (Cg * Rn) X / Cg := by
  rw [le_div_iff₀ hCg, mul_comm]
  exact le_max_left _ _

theorem le_mul_max_mul_div {Cg Rn X : ℝ} (hCg : 0 < Cg) :
    X ≤ Cg * (max (Cg * Rn) X / Cg) := by
  rw [mul_div_cancel₀ _ hCg.ne']
  exact le_max_right _ _

theorem sub_div_div_le_of_sub_mul_le {Cg M v τ cs : ℝ} (hCg : 0 < Cg) (hM : 0 < M)
    (hg : (v - τ) * M ≤ cs) : v - cs / Cg / (M / Cg) ≤ τ := by
  have e : cs / Cg / (M / Cg) = cs / M := by field_simp
  rw [e]
  have h : v - τ ≤ cs / M := by rw [le_div_iff₀ hM]; exact hg
  linarith only [h]

theorem le_sub_div_of_le_of_le_mul_sub {Q s a θ β : ℝ} (hQ : 0 < Q) (hθ : θ ≤ β)
    (ha : β ≤ Q * (s - a)) : a ≤ s - θ / Q := by
  have h1 : θ / Q ≤ s - a := (div_le_iff₀ hQ).mpr (by rw [mul_comm]; linarith)
  linarith

theorem mul_sub_le_mul_inv_of_sub_div_le {c σ t θ s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (h : σ - t / c ≤ θ * (c * s)⁻¹) : c * σ - t ≤ θ * s⁻¹ := by
  have h' := mul_le_mul_of_nonneg_left h hc.le
  have e1 : c * (σ - t / c) = c * σ - t := by
    rw [mul_sub, mul_div_cancel₀ t hc.ne']
  have e2 : c * (θ * (c * s)⁻¹) = θ * s⁻¹ := by
    field_simp
  rw [e1, e2] at h'
  exact h'

theorem mul_max_le_inv_two_mul_of_le_one {Rz q C t v : ℝ} (hC : 0 < C)
    (h : 2 * C * max Rz q * (t - v) ≤ 1) : (t - v) * max q Rz ≤ 1 / (2 * C) := by
  rw [le_div_iff₀ (by positivity), max_comm]
  have e : (t - v) * max Rz q * (2 * C) = 2 * C * max Rz q * (t - v) := by ring
  rw [e]
  exact h

theorem div_le_of_le_mul_of_pos (T₀ c a : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h : ∀ n, T₀ n ≤ c n * a n) : ∀ n, T₀ n / c n ≤ a n := fun n => by
  rw [div_le_iff₀ (hc n)]
  linarith [h n]

theorem le_of_max_one_div_le_div {c : ℝ} (hc : 0 < c) {T₀ t : ℝ}
    (h : max 1 (T₀ / c) ≤ t / c) : T₀ ≤ t :=
  (div_le_div_iff_of_pos_right hc).mp ((le_max_right _ _).trans h)

theorem scaled_inverse_square_mul_square (K κ x : ℝ) (hx : x ≠ 0) :
    K * (x ^ 2)⁻¹ * (κ * x) ^ 2 = κ ^ 2 * K := by
  rw [mul_pow]
  calc K * (x ^ 2)⁻¹ * (κ ^ 2 * x ^ 2) = κ ^ 2 * K * ((x ^ 2)⁻¹ * x ^ 2) := by ring
    _ = κ ^ 2 * K := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hx), mul_one]

theorem sqrt_three_scaled_inverse_square (K σ κ x : ℝ) (hx : x ≠ 0) :
    K * (x ^ 2)⁻¹ * (Real.sqrt 3 * (σ * κ * x)) ^ 2 =
      3 * σ ^ 2 * (κ ^ 2 * K) := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  calc K * (x ^ 2)⁻¹ * (3 * (σ * κ * x) ^ 2) =
        3 * (K * (x ^ 2)⁻¹ * ((σ * κ) * x) ^ 2) := by ring
    _ = 3 * ((σ * κ) ^ 2 * K) := by
      rw [scaled_inverse_square_mul_square K (σ * κ) x hx]
    _ = 3 * σ ^ 2 * (κ ^ 2 * K) := by ring

theorem sub_div_mul_square_eq (t v x : ℝ) (hx : x ≠ 0) :
    v = t - (t - v) / x ^ 2 * x ^ 2 := by
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hx)]
  ring

end DifferentialGeometry.Analysis
