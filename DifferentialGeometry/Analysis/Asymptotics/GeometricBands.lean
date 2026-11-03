module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_geometric_band {a b t : ℝ} (ha : 0 < a) (hb : 1 < b) (ht : a < t) :
    ∃! k : ℕ, a * b ^ k < t ∧ t ≤ a * b ^ (k + 1) := by
  have hex : ∃ j : ℕ, t ≤ a * b ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (t / a) hb
    rw [div_lt_iff₀ ha] at hj
    exact ⟨j, by simpa only [mul_comm] using hj.le⟩
  have hfind := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ¬ t ≤ a * b ^ j :=
    fun j hj => Nat.find_min hex hj
  cases hj : Nat.find hex with
  | zero =>
      rw [hj, pow_zero, mul_one] at hfind
      linarith
  | succ k =>
      have hlower : a * b ^ k < t := by
        have h : ¬ t ≤ a * b ^ k := hmin k (by omega)
        exact lt_of_not_ge h
      have hupper : t ≤ a * b ^ (k + 1) := by
        rw [hj] at hfind
        exact hfind
      refine ⟨k, ⟨hlower, hupper⟩, ?_⟩
      intro l hl
      rcases lt_trichotomy k l with hkl | hkl | hlk
      · have hpow : b ^ (k + 1) ≤ b ^ l := pow_le_pow_right₀ hb.le (by omega)
        have hle : a * b ^ (k + 1) ≤ a * b ^ l :=
          mul_le_mul_of_nonneg_left hpow ha.le
        linarith [hl.1]
      · exact hkl.symm
      · have hpow : b ^ (l + 1) ≤ b ^ k := pow_le_pow_right₀ hb.le (by omega)
        have hle : a * b ^ (l + 1) ≤ a * b ^ k :=
          mul_le_mul_of_nonneg_left hpow ha.le
        linarith [hl.2]

theorem geometric_band_shift_window_of_four_thirds_le
    {a b t r : ℝ} {k : ℕ} (ha : 0 < a) (hb : 4 / 3 ≤ b)
    (ht : a * b ^ (k + 1) < t) (hr : 2 * r ^ 2 < t) :
    a * b ^ (k + 1) < t - r ^ 2 / 2 ∨
      (a * b ^ k < t - r ^ 2 / 2 ∧ t - r ^ 2 / 2 ≤ a * b ^ (k + 1)) := by
  by_cases h : a * b ^ (k + 1) < t - r ^ 2 / 2
  · exact Or.inl h
  · refine Or.inr ⟨?_, le_of_not_gt h⟩
    have hb0 : 0 < b := by linarith
    have hc : 0 < a * b ^ k := mul_pos ha (pow_pos hb0 k)
    have ht' : a * b ^ k * b < t := by
      rw [pow_succ] at ht
      linarith
    have hcoef : (1 : ℝ) ≤ 3 / 4 * b := by linarith
    have hcle : a * b ^ k ≤ 3 / 4 * (a * b ^ k * b) := by
      nlinarith [mul_le_mul_of_nonneg_left hcoef hc.le]
    nlinarith

end DifferentialGeometry.Analysis
