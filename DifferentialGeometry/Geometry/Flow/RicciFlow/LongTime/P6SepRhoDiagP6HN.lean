import Mathlib
import DifferentialGeometry.Topology.Sequences.EventualDiagonal

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem hT₀_of_tendsto_P6HN {σ R : ℕ → ℝ} (hR : ∀ n, 0 < R n) {B : ℕ → ℕ}
    (hB : Tendsto B atTop atTop) :
    ∀ b : ℝ, ∀ᶠ n in atTop, σ n - (B n : ℝ) / R n ≤ σ n - b / R n := by
  intro b
  filter_upwards [hB.eventually_ge_atTop ⌈b⌉₊] with n hn
  have hb : b ≤ (B n : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast hn)
  have := div_le_div_of_nonneg_right hb (hR n).le
  linarith

theorem exists_diag_window_P6HN {σ R : ℕ → ℝ} (hR : ∀ n, 0 < R n) {W : ℕ → ℕ → Prop}
    (hW : ∀ k, ∀ᶠ n in atTop, W k n) :
    ∃ B : ℕ → ℕ, Tendsto B atTop atTop ∧
      (∀ b : ℝ, ∀ᶠ n in atTop, σ n - (B n : ℝ) / R n ≤ σ n - b / R n) ∧
      ∀ᶠ n in atTop, W (B n) n := by
  obtain ⟨B, hB, hev⟩ := exists_tendsto_atTop_eventually_diagonal hW
  exact ⟨B, hB, hT₀_of_tendsto_P6HN hR hB, hev⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
