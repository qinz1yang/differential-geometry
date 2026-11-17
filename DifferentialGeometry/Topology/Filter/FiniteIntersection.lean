module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem exists_frequent_index {n : ℕ} (Pr : Fin n → ℝ → Prop)
    (hmono : ∀ i δ δ', δ ≤ δ' → Pr i δ → Pr i δ')
    (h : ∀ δ : ℝ, 0 < δ → ∃ i, Pr i δ) : ∃ i, ∀ δ : ℝ, 0 < δ → Pr i δ := by
  by_contra hcon
  push Not at hcon
  choose δ hδ hP using hcon
  have hsum0 : 0 ≤ ∑ i, (δ i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (hδ i)).le
  have hmle : ∀ i, (1 + ∑ i, (δ i)⁻¹)⁻¹ ≤ δ i := fun i => by
    have h1 : (δ i)⁻¹ ≤ 1 + ∑ i, (δ i)⁻¹ := by
      have := Finset.single_le_sum (f := fun i => (δ i)⁻¹)
        (fun j _ => (inv_pos.mpr (hδ j)).le) (Finset.mem_univ i)
      linarith
    simpa using inv_anti₀ (inv_pos.mpr (hδ i)) h1
  obtain ⟨i, hi⟩ := h ((1 + ∑ i, (δ i)⁻¹)⁻¹) (inv_pos.mpr (by linarith))
  exact hP i (hmono i _ (δ i) (hmle i) hi)

end DifferentialGeometry.Topology
