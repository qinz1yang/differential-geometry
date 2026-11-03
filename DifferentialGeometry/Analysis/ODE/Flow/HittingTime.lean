module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis.ODE

theorem exists_uniform_hitting_time
    {M : Type*} [TopologicalSpace M] {Φ : ℝ → M → M} {C O : Set M}
    (hC : IsCompact C) (hO : IsOpen O) (hΦ : ∀ t : ℝ, Continuous (Φ t))
    (h : ∀ x ∈ C, ∃ t : ℝ, 0 ≤ t ∧ Φ t x ∈ O) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ x ∈ C, ∃ t ∈ Icc 0 T, Φ t x ∈ O := by
  set U : {t : ℝ // 0 ≤ t} → Set M := fun t => (Φ t.1) ⁻¹' O with hU
  have hUo : ∀ t, IsOpen (U t) := fun t => hO.preimage (hΦ t.1)
  have hcov : C ⊆ ⋃ t, U t := fun x hx => by
    obtain ⟨t, ht, hmem⟩ := h x hx
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hmem⟩
  obtain ⟨sf, hsf⟩ := hC.elim_finite_subcover U hUo hcov
  classical
  refine ⟨sf.sum (fun t => t.1), Finset.sum_nonneg fun t _ => t.2, fun x hx => ?_⟩
  obtain ⟨t, ht, hmem⟩ := mem_iUnion₂.1 (hsf hx)
  exact ⟨t.1, ⟨t.2, Finset.single_le_sum (f := fun t : {t : ℝ // 0 ≤ t} => t.1)
    (fun t _ => t.2) ht⟩, hmem⟩

end DifferentialGeometry.Analysis.ODE
