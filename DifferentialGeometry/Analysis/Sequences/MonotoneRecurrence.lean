module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

open Set Filter Real Metric Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_deficit_zero_of_monotone_recurrence
    {l L : ℝ} (hL : 0 < L)
    {a b c : ℕ → ℝ}
    (hwin : ∀ n, 0 ≤ a n ∧ a n ≤ b n ∧ L ≤ a n + b n ∧ a n + b n < l)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ a n + (L - a n) / 3)
    (ha : ∀ n, a (n + 1) = min (c n) (b n - (L - a n) / 3))
    (hb : ∀ n, b (n + 1) = max (c n) (b n - (L - a n) / 3)) :
    Tendsto (fun n => a n + b n - (a (n + 1) + b (n + 1))) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, a n ∈ Icc (L / 6) l ∧ b n ∈ Icc (L / 6) l := by
  let r : ℕ → ℝ := fun n => a n + b n
  let h : ℕ → ℝ := fun n => (L - a n) / 3
  have hsum (n : ℕ) : r (n + 1) = c n + b n - h n := by
    dsimp only [r]
    rw [ha, hb, min_add_max]
    ring
  have hanti : Antitone r := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hsum]
    have hn := (hc n).2
    dsimp only [r, h]
    linarith
  have hr := tendsto_atTop_ciInf hanti
    (show BddBelow (range r) from ⟨L, by
      rintro v ⟨n, rfl⟩
      exact (hwin n).2.2.1⟩)
  have hδ : Tendsto (fun n => r n - r (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using hr.sub (hr.comp (tendsto_add_atTop_nat 1))
  refine ⟨hδ, ?_⟩
  have hsmall := Metric.tendsto_nhds.mp hδ (L / 6) (by positivity)
  have hnext : ∀ᶠ n in atTop, a (n + 1) ∈ Icc (L / 6) l ∧
      b (n + 1) ∈ Icc (L / 6) l := by
    filter_upwards [hsmall] with n hn
    have hw := hwin n
    have hw' := hwin (n + 1)
    have hδlt : r n - r (n + 1) < L / 6 :=
      (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hn)
    rw [hsum] at hδlt
    have hclower : L / 6 ≤ c n := by
      dsimp only [r, h] at hδlt
      linarith [hw.1]
    have hbharms : L / 6 ≤ b n - h n := by
      dsimp only [h]
      linarith [hw.1, hw.2.1, hw.2.2.1]
    have halower : L / 6 ≤ a (n + 1) := by
      rw [ha]
      exact le_min hclower hbharms
    have haul : a (n + 1) ≤ l := by
      linarith [hw'.1, hw'.2.1, hw'.2.2.2]
    have hbul : b (n + 1) ≤ l := by
      linarith [hw'.1, hw'.2.1, hw'.2.2.2]
    exact ⟨⟨halower, haul⟩, ⟨halower.trans hw'.2.1, hbul⟩⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnext
  apply eventually_atTop.mpr
  refine ⟨N + 1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact hN m (by omega)

end DifferentialGeometry.Analysis
