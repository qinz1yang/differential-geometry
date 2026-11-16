module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Filter

theorem exists_tendsto_atTop_eventually_diagonal {P : ℕ → ℕ → Prop}
    (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, P (j n) n := by
  classical
  choose N hN using fun k => eventually_atTop.mp (h k)
  let j (n : ℕ) := Nat.findGreatest (fun k => N k ≤ n) n
  refine ⟨j, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    refine ⟨max (N k) k, fun n hn => ?_⟩
    exact Nat.le_findGreatest ((le_max_right _ _).trans hn)
      ((le_max_left _ _).trans hn)
  · refine eventually_atTop.mpr ⟨N 0, fun n hn => hN (j n) n ?_⟩
    exact Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn

theorem eventually_sub_div_le_of_tendsto_atTop {σ R : ℕ → ℝ} (hR : ∀ n, 0 < R n) {B : ℕ → ℕ}
    (hB : Tendsto B atTop atTop) :
    ∀ b : ℝ, ∀ᶠ n in atTop, σ n - (B n : ℝ) / R n ≤ σ n - b / R n := by
  intro b
  filter_upwards [hB.eventually_ge_atTop ⌈b⌉₊] with n hn
  have hb : b ≤ (B n : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast hn)
  have := div_le_div_of_nonneg_right hb (hR n).le
  linarith

theorem exists_diag_window {σ R : ℕ → ℝ} (hR : ∀ n, 0 < R n) {W : ℕ → ℕ → Prop}
    (hW : ∀ k, ∀ᶠ n in atTop, W k n) :
    ∃ B : ℕ → ℕ, Tendsto B atTop atTop ∧
      (∀ b : ℝ, ∀ᶠ n in atTop, σ n - (B n : ℝ) / R n ≤ σ n - b / R n) ∧
      ∀ᶠ n in atTop, W (B n) n := by
  obtain ⟨B, hB, hev⟩ := exists_tendsto_atTop_eventually_diagonal hW
  exact ⟨B, hB, eventually_sub_div_le_of_tendsto_atTop hR hB, hev⟩

end Filter
