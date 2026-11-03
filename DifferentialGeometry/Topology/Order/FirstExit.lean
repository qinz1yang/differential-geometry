module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Tactic

@[expose] public section

namespace DifferentialGeometry.Topology

theorem exists_first_notMem_of_isOpen {X : Type*} [TopologicalSpace X] {O : Set X}
    (hO : IsOpen O) {γ : ℝ → X} (hγ : ContinuousOn γ (Set.Icc 0 1))
    (h0 : γ 0 ∈ O) (hex : ∃ t ∈ Set.Icc 0 1, γ t ∉ O) :
    ∃ t ∈ Set.Ioc 0 1, γ t ∉ O ∧ ∀ s ∈ Set.Ico 0 t, γ s ∈ O := by
  set T := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ γ t ∉ O} with hT
  have hTc : IsClosed T :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl
  have hTne : T.Nonempty := by
    obtain ⟨t, ht, htO⟩ := hex
    exact ⟨t, ht, htO⟩
  have hTb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have hmem := hTc.csInf_mem hTne hTb
  have hpos : 0 < sInf T := by
    rcases hmem.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hmem.2
      rw [← h]
      exact h0
  refine ⟨sInf T, ⟨hpos, hmem.1.2⟩, hmem.2, fun s hs => ?_⟩
  by_contra hno
  have := csInf_le hTb ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hno⟩
  linarith [hs.2]

end DifferentialGeometry.Topology
