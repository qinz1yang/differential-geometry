module

public import DifferentialGeometry.Analysis.Calculus.IntervalPartition
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem exists_partition_subordinate_of_isCompact_Icc {v w : ℝ} (hw : 0 < w) (hwv : w < v)
    {F : Set ℝ} (hF : F.Finite) (hwF : w ∉ F) (O : ℝ → Set ℝ)
    (hO : ∀ s ∈ Icc 0 v, IsOpen (O s) ∧ s ∈ O s) :
    ∃ (n : ℕ) (c : ℕ → ℝ), c 0 = 0 ∧ c n = v ∧
      (∀ k < n, c k < c (k + 1)) ∧
      (∀ m, 0 < m → m < n → c m ∉ F) ∧
      (∃ m, 0 < m ∧ m < n ∧ c m = w) ∧
      (∀ m ≤ n, c m ∈ Icc 0 v) ∧
      (∀ k < n, ∃ s ∈ Icc 0 v, Icc (c k) (c (k + 1)) ⊆ O s) := by
  classical
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := v))
    (c := fun i : Icc (0 : ℝ) v => O i) (fun i => (hO i i.2).1)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hO x hx).2⟩)
  obtain ⟨N₁, q₁, hN₁, hq₁0, hq₁N, hq₁s, hq₁F, hq₁I⟩ :=
    DifferentialGeometry.Analysis.exists_strictMono_partition_avoiding_finite hw hδ hF
  obtain ⟨N₂, q₂, hN₂, hq₂0, hq₂N, hq₂s, hq₂F, hq₂I⟩ :=
    DifferentialGeometry.Analysis.exists_strictMono_partition_avoiding_finite hwv hδ hF
  let c : ℕ → ℝ := fun m => if m ≤ N₁ then q₁ m else q₂ (m - N₁)
  have hc₁ : ∀ m ≤ N₁, c m = q₁ m := fun m hm => ite_eq_left hm
  have hc₂ : ∀ m, N₁ ≤ m → c m = q₂ (m - N₁) := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [hc₁ _ le_rfl, hq₁N, Nat.sub_self, hq₂0]
    · exact ite_eq_right (by omega)
  have hstep : ∀ k < N₁ + N₂, c k < c (k + 1) ∧ c (k + 1) - c k < δ := by
    intro k hk
    by_cases h : k < N₁
    · rw [hc₁ k h.le, hc₁ (k + 1) h]
      exact hq₁s k h
    · rw [hc₂ k (by omega), hc₂ (k + 1) (by omega), show k + 1 - N₁ = k - N₁ + 1 by omega]
      exact hq₂s _ (by omega)
  refine ⟨N₁ + N₂, c, ?_, ?_, fun k hk => (hstep k hk).1, ?_, ⟨N₁, hN₁, by omega, ?_⟩, ?_, ?_⟩
  · rw [hc₁ 0 (Nat.zero_le _), hq₁0]
  · rw [hc₂ _ (by omega), show N₁ + N₂ - N₁ = N₂ by omega, hq₂N]
  · intro m hm hmn
    by_cases h : m < N₁
    · rw [hc₁ m h.le]
      exact hq₁F m hm h
    by_cases h' : m = N₁
    · subst h'
      rw [hc₁ _ le_rfl, hq₁N]
      exact hwF
    · rw [hc₂ m (by omega)]
      exact hq₂F _ (by omega) (by omega)
  · rw [hc₁ _ le_rfl, hq₁N]
  · intro m hm
    by_cases h : m ≤ N₁
    · rw [hc₁ m h]
      exact Icc_subset_Icc le_rfl hwv.le (hq₁I m h)
    · rw [hc₂ m (by omega)]
      exact Icc_subset_Icc hw.le le_rfl (hq₂I _ (by omega))
  · intro k hk
    have hmem : c k ∈ Icc 0 v := by
      by_cases h : k ≤ N₁
      · rw [hc₁ k h]
        exact Icc_subset_Icc le_rfl hwv.le (hq₁I k h)
      · rw [hc₂ k (by omega)]
        exact Icc_subset_Icc hw.le le_rfl (hq₂I _ (by omega))
    obtain ⟨i, hi⟩ := hball (c k) hmem
    refine ⟨i, i.2, fun y hy => hi ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.2, (hstep k hk).2]

end DifferentialGeometry.Topology
