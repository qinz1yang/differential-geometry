module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem flowLine_mem_interior_of_frontier_subset_level {X : Type*} [TopologicalSpace X]
    {K : Set X} {ρ : X → ℝ} {flow : ℝ → X → X} {x : X} {T hi : ℝ}
    (hflow : Continuous fun s => flow s x) (h0 : flow 0 x = x)
    (hmono : ∀ s ∈ Icc 0 T, ρ (flow s x) = ρ x - s) (hT : 0 ≤ T)
    (hK : IsClosed K) (hKsub : K ⊆ {y | ρ y ≤ hi})
    (hfront : frontier K ⊆ {y | ρ y = hi}) (hx : x ∈ interior K) :
    flow T x ∈ interior K := by
  let P : Set X := (fun s => flow s x) '' Icc 0 T
  have hPc : IsPreconnected P :=
    isPreconnected_Icc.image _ hflow.continuousOn
  have hPsub : P ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases hmem : flow s x ∈ interior K
    · exact Or.inl hmem
    · by_cases hKmem : flow s x ∈ K
      · exfalso
        have hfr : flow s x ∈ frontier K := by
          rw [frontier, hK.closure_eq]
          exact ⟨hKmem, hmem⟩
        have hlevel : ρ (flow s x) = hi := hfront hfr
        have hmono_s : ρ (flow s x) = ρ x - s := hmono s hs
        have hxhi : ρ x ≤ hi := hKsub (interior_subset hx)
        rcases hs.1.eq_or_lt with hs0 | hs0
        · exact hmem (by rw [← hs0, h0]; exact hx)
        · linarith
      · exact Or.inr hKmem
  have hP := hPc.subset_left_of_subset_union isOpen_interior hK.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hPsub
    ⟨flow 0 x, ⟨⟨0, ⟨le_rfl, hT⟩, rfl⟩, by rw [h0]; exact hx⟩⟩
  exact hP ⟨T, ⟨hT, le_rfl⟩, rfl⟩

end DifferentialGeometry.Topology
