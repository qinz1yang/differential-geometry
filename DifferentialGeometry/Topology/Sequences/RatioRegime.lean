module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

noncomputable section
open Set Filter

namespace DifferentialGeometry.Topology.Sequences

theorem exists_ratio_bdd_or_reverse {r nr : ℕ → ℝ} (hnr : ∀ n, 0 < nr n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n, r (φ n) ≤ Λ * nr (φ n)) ∨
        ((∀ n, nr (φ n) ≤ r (φ n)) ∧
          Tendsto (fun n => r (φ n) / nr (φ n)) atTop atTop)) := by
  by_cases hbounded : ∃ Λ : ℝ, ∃ᶠ n in atTop, r n / nr n ≤ Λ
  · obtain ⟨Λ, hΛ⟩ := hbounded
    obtain ⟨φ, hφ, hbound⟩ := extraction_of_frequently_atTop hΛ
    refine ⟨φ, hφ, Or.inl ⟨max Λ 1, le_max_right _ _, ?_⟩⟩
    intro n
    exact (div_le_iff₀ (hnr (φ n))).mp ((hbound n).trans (le_max_left _ _))
  · have hlim : Tendsto (fun n => r n / nr n) atTop atTop := by
      apply tendsto_atTop.mpr
      intro B
      have hB : ¬ ∃ᶠ n in atTop, r n / nr n ≤ B := fun h => hbounded ⟨B, h⟩
      have hgt : ∀ᶠ n in atTop, B < r n / nr n := by
        simpa only [not_frequently, not_le] using hB
      exact hgt.mono fun _ h => h.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop 1)
    let φ : ℕ → ℕ := fun n => n + N
    have hφ : StrictMono φ := fun i j h => Nat.add_lt_add_right h N
    refine ⟨φ, hφ, Or.inr ⟨?_, hlim.comp hφ.tendsto_atTop⟩⟩
    intro n
    have h := (le_div_iff₀ (hnr (φ n))).mp (hN (φ n) (Nat.le_add_left N n))
    simpa only [one_mul] using h

end DifferentialGeometry.Topology.Sequences
