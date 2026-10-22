import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HscaleKSepRhoP6HN

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_tendsto_eventually_P6HN {P : ℕ → ℕ → Prop}
    (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ B : ℕ → ℕ, Tendsto B atTop atTop ∧ ∀ᶠ n in atTop, P (B n) n := by
  classical
  choose N hN using fun k => eventually_atTop.mp (h k)
  set M : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup N with hMdef
  have hNM : ∀ k, N k ≤ M k := fun k =>
    Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hMmono : Monotone M := fun a b hab =>
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hab))
  refine ⟨fun n => Nat.findGreatest (fun k => M k ≤ n) n, ?_, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun K => ⟨max K (M K), fun n hn => ?_⟩
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  · refine eventually_atTop.mpr ⟨M 0, fun n hn => ?_⟩
    have hspec : M (Nat.findGreatest (fun k => M k ≤ n) n) ≤ n :=
      Nat.findGreatest_spec (P := fun k => M k ≤ n) (Nat.zero_le n) hn
    exact hN _ n ((hNM _).trans hspec)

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
  obtain ⟨B, hB, hev⟩ := exists_tendsto_eventually_P6HN hW
  exact ⟨B, hB, hT₀_of_tendsto_P6HN hR hB, hev⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
