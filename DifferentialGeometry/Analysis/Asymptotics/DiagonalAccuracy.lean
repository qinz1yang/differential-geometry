module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_antitone_tendsto_zero_le (T : ℝ → ℝ) :
    ∃ (start : ℝ) (acc : ℝ → ℝ), 0 < start ∧ (∀ t, start ≤ t → 0 < acc t) ∧
      AntitoneOn acc (Ici start) ∧ Tendsto acc atTop (𝓝 0) ∧
      ∀ t, start ≤ t → T (acc t) ≤ t := by
  classical
  let S : ℕ → ℝ := fun n => (n : ℝ) + 1 + ∑ k ∈ Finset.range (n + 1), |T (1 / ((k : ℝ) + 1))|
  have hSge : ∀ n : ℕ, (n : ℝ) + 1 ≤ S n := fun n => by
    have : 0 ≤ ∑ k ∈ Finset.range (n + 1), |T (1 / ((k : ℝ) + 1))| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    simp only [S]; linarith
  have hSmono : Monotone S := by
    intro a b hab
    have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
    have h2 : ∑ k ∈ Finset.range (a + 1), |T (1 / ((k : ℝ) + 1))| ≤
        ∑ k ∈ Finset.range (b + 1), |T (1 / ((k : ℝ) + 1))| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => abs_nonneg _)
    simp only [S]; linarith
  have hST : ∀ n : ℕ, T (1 / ((n : ℝ) + 1)) ≤ S n := fun n => by
    have : |T (1 / ((n : ℝ) + 1))| ≤ ∑ k ∈ Finset.range (n + 1), |T (1 / ((k : ℝ) + 1))| :=
      Finset.single_le_sum (f := fun k : ℕ => |T (1 / ((k : ℝ) + 1))|)
        (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ n)
    have h2 := le_abs_self (T (1 / ((n : ℝ) + 1)))
    simp only [S]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let N : ℝ → ℕ := fun t => Nat.findGreatest (fun n => S n ≤ t) ⌊t⌋₊
  have hN_le : ∀ t, S 0 ≤ t → S (N t) ≤ t := fun t ht =>
    Nat.findGreatest_spec (P := fun n => S n ≤ t) (Nat.zero_le _) ht
  have hN_ge : ∀ t m, S m ≤ t → m ≤ N t := fun t m hm => by
    refine Nat.le_findGreatest ?_ hm
    have : (m : ℝ) ≤ t := by have := hSge m; linarith
    exact Nat.le_floor this
  have hNmono : ∀ s t, s ≤ t → N s ≤ N t := fun s t hst => by
    by_cases h : S 0 ≤ s
    · exact hN_ge t _ ((hN_le s h).trans hst)
    · have : N s = 0 := by
        by_contra hne
        have h1 : S (N s) ≤ s := (Nat.findGreatest_eq_iff.mp rfl).2.1 hne
        exact h (le_trans (hSmono (Nat.zero_le _)) h1)
      omega
  have hdec : ∀ ε : ℝ, 0 < ε → ∃ T' : ℝ, ∀ t, T' ≤ t → 1 / ((N t : ℝ) + 1) < ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    refine ⟨S m, fun t ht => ?_⟩
    have h1 : (m : ℝ) ≤ N t := by exact_mod_cast hN_ge t m ht
    have : 1 / ε < (N t : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at this
    linarith
  refine ⟨S 0, fun t => 1 / ((N t : ℝ) + 1), ?_, ?_, ?_, ?_, ?_⟩
  · have := hSge 0; simp at this; linarith
  · intro t _; positivity
  · intro s _ t _ hst
    have : (N s : ℝ) ≤ N t := by exact_mod_cast hNmono s t hst
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨T', hT'⟩ := hdec ε hε
    exact ⟨T', fun t ht => by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact hT' t ht⟩
  · intro t ht
    exact (hST (N t)).trans (hN_le t ht)

end DifferentialGeometry.Analysis
