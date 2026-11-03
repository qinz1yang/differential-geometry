module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Tactic

@[expose] public section

namespace DifferentialGeometry.Topology

theorem exists_last_mem_of_isClosed {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsClosed C) {γ : ℝ → X} (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hex : ∃ t ∈ Set.Icc 0 1, γ t ∈ C) :
    ∃ t ∈ Set.Icc 0 1, γ t ∈ C ∧ ∀ s ∈ Set.Ioc t 1, γ s ∉ C := by
  set T := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ γ t ∈ C} with hT
  have hTc : IsClosed T :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hC
  have hTne : T.Nonempty := by
    obtain ⟨t, ht, htC⟩ := hex
    exact ⟨t, ht, htC⟩
  have hTb : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  have hmem := hTc.csSup_mem hTne hTb
  refine ⟨sSup T, hmem.1, hmem.2, fun s hs hsC => ?_⟩
  have := le_csSup hTb ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hsC⟩
  linarith [hs.1]

end DifferentialGeometry.Topology
