module

public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.MinMax
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Analysis.Order

theorem eventually_mul_lt_of_le_mul_max {s q R : ℕ → ℝ} (hRpos : ∀ n, 0 < R n)
    (hRQ : ∀ᶠ n in atTop, R n ≤ q n)
    (hscale : ∀ n : ℕ, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (q n) ≤ s n) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M * R n < s n := by
  rcases le_or_gt M 0 with hM | hM
  · filter_upwards with n
    have hshift : (0 : ℝ) < (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hmaxpos : (0 : ℝ) < max ((n : ℝ) + 1) (q n) :=
      lt_of_lt_of_le hshift (le_max_left _ _)
    have hspos : 0 < s n := lt_of_lt_of_le (mul_pos hshift hmaxpos) (hscale n)
    have hMR : M * R n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM (hRpos n).le
    linarith
  · have hshift : ∀ᶠ n : ℕ in atTop, M < (n : ℝ) + 1 := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop M] with n hn
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    filter_upwards [hRQ, hshift] with n hRQn hnM
    have hmaxpos : (0 : ℝ) < max ((n : ℝ) + 1) (q n) := by
      have hshift0 : (0 : ℝ) < (n : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      exact lt_of_lt_of_le hshift0 (le_max_left _ _)
    have h1 : M * R n ≤ M * max ((n : ℝ) + 1) (q n) :=
      mul_le_mul_of_nonneg_left (hRQn.trans (le_max_right _ _)) hM.le
    have h2 : M * max ((n : ℝ) + 1) (q n) < ((n : ℝ) + 1) * max ((n : ℝ) + 1) (q n) :=
      mul_lt_mul_of_pos_right hnM hmaxpos
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (hscale n))

theorem depth_advance (𝒟 : Set ℝ) {τ₀ c : ℝ} (hc : 0 < c) (h0 : (0 : ℝ) ∈ 𝒟)
    (hdown : ∀ d ∈ 𝒟, ∀ d' : ℝ, 0 ≤ d' → d' ≤ d → d' ∈ 𝒟)
    (hstep : ∀ d ∈ 𝒟, d < τ₀ → ∃ e ∈ 𝒟, d + c ≤ e) :
    ∀ d : ℝ, 0 ≤ d → d < τ₀ → d ∈ 𝒟 := by
  have key : ∀ n : ℕ, ∀ d : ℝ, 0 ≤ d → d ≤ n * c → d < τ₀ → d ∈ 𝒟 := by
    intro n
    induction n with
    | zero =>
      intro d hd0 hdn _
      have hd : d = 0 := le_antisymm (by simpa using hdn) hd0
      exact hd ▸ h0
    | succ n ih =>
      intro d hd0 hdn hdτ
      by_cases hle : d ≤ n * c
      · exact ih d hd0 hle hdτ
      · rw [not_le] at hle
        have hn0 : 0 ≤ (n : ℝ) * c := by positivity
        have hmem := ih ((n : ℝ) * c) hn0 le_rfl (by linarith)
        obtain ⟨e, he, hce⟩ := hstep _ hmem (by linarith)
        push_cast at hdn
        exact hdown e he d hd0 (by linarith)
  intro d hd0 hdτ
  obtain ⟨n, hn⟩ := Archimedean.arch d hc
  exact key n d hd0 (by simpa [nsmul_eq_mul] using hn) hdτ

theorem lt_of_le_max {c Θ R Qt : ℕ → ℝ} (hQt : ∀ n, Qt n < R n)
    (hR1 : ∀ n : ℕ, (n : ℝ) + 1 < R n) (henv : ∀ n, c n * Θ n ≤ max (Qt n) ((n : ℝ) + 1)) :
    ∀ n, c n * Θ n < R n :=
  fun n => (henv n).trans_lt (max_lt (hQt n) (hR1 n))


theorem exists_add_nat_inv_le_and_lt {ε₀ : ℝ} (hε₀ : 0 < ε₀) (B : ℝ) :
    ∃ N : ℕ, ∀ m : ℕ, 1 / (((m + N : ℕ) : ℝ) + 1) ≤ ε₀ ∧ B < ((m + N : ℕ) : ℝ) + 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / ε₀) B)
  refine ⟨N, fun m => ⟨?_, ?_⟩⟩
  · have h1 : 1 / ε₀ < (N : ℝ) := (le_max_left _ _).trans_lt hN
    have h2 : 1 < (N : ℝ) * ε₀ := (div_lt_iff₀ hε₀).1 h1
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  · have h1 : B < (N : ℝ) := (le_max_right _ _).trans_lt hN
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    linarith

end DifferentialGeometry.Analysis.Order
