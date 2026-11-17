module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.MinMax
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter

namespace DifferentialGeometry.Analysis

theorem exists_envelope (τ : ℕ → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (ha1 : ∀ j, a j ≤ 1)
    (ha0 : Filter.Tendsto a Filter.atTop (nhds 0)) :
    ∃ b : ℝ → ℝ, (∀ t, 0 ≤ b t) ∧ Filter.Tendsto b Filter.atTop (nhds 0) ∧
      ∀ j, a j ≤ b (τ j) := by
  have hbdd : ∀ t : ℝ, BddAbove (a '' {j | t ≤ τ j}) := fun t =>
    ⟨1, by rintro x ⟨j, -, rfl⟩; exact ha1 j⟩
  refine ⟨fun t => sSup (a '' {j | t ≤ τ j}), fun t => ?_, ?_, fun j => ?_⟩
  · exact Real.sSup_nonneg (by rintro x ⟨j, -, rfl⟩; exact (ha j).le)
  · refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha0 (ε / 2) (by linarith)
    refine ⟨∑ j ∈ Finset.range N, |τ j| + 1, fun t ht => ?_⟩
    have hle : sSup (a '' {j | t ≤ τ j}) ≤ ε / 2 := by
      refine Real.sSup_le ?_ (by linarith)
      rintro x ⟨j, hj, rfl⟩
      have hjN : N ≤ j := by
        by_contra hlt
        have hmem : j ∈ Finset.range N := Finset.mem_range.2 (not_le.1 hlt)
        have h1 : |τ j| ≤ ∑ i ∈ Finset.range N, |τ i| :=
          Finset.single_le_sum (fun i _ => abs_nonneg (τ i)) hmem
        have h2 := le_abs_self (τ j)
        have h3 : t ≤ τ j := hj
        linarith
      have := hN j hjN
      rw [Real.dist_eq, sub_zero, abs_of_pos (ha j)] at this
      linarith
    have hnn : 0 ≤ sSup (a '' {j | t ≤ τ j}) :=
      Real.sSup_nonneg (by rintro x ⟨j, -, rfl⟩; exact (ha j).le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · exact le_csSup (hbdd _) ⟨j, (le_rfl : τ j ≤ τ j), rfl⟩

end DifferentialGeometry.Analysis
