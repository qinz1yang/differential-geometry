module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.Compactness

theorem exists_uniform_index_of_forall {α : Type*} {n : ℕ}
    (r : Fin (n + 1) → α → Prop)
    (hmono : ∀ i j : Fin (n + 1), i ≤ j → ∀ a, r i a → r j a)
    (s : Set α) (c : Fin (n + 1) → ℝ) {c₀ : ℝ} (h0 : c 0 ≤ c₀)
    (h : ∀ a ∈ s, ∃ i, c i ≤ c₀ ∧ r i a) :
    ∃ i, c i ≤ c₀ ∧ ∀ a ∈ s, r i a := by
  classical
  let T : Finset (Fin (n + 1)) := Finset.univ.filter fun i => c i ≤ c₀
  have h0T : (0 : Fin (n + 1)) ∈ T := by
    simp [T, h0]
  refine ⟨T.max' ⟨0, h0T⟩, (Finset.mem_filter.mp (T.max'_mem ⟨0, h0T⟩)).2, ?_⟩
  intro a ha
  obtain ⟨i, hi, hri⟩ := h a ha
  exact hmono i (T.max' ⟨0, h0T⟩)
    (T.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) a hri

end DifferentialGeometry.Topology.Compactness
