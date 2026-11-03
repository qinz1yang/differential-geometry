module

public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.UnitInterval

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_initial_subarc_to_frontier {X : Type*} [TopologicalSpace X] {γ : unitInterval → X}
    (hγ : Topology.IsEmbedding γ) {U : Set X} (hU : IsOpen U) (h0 : γ 0 ∈ U)
    (h1 : γ 1 ∉ U) :
    ∃ t : unitInterval, γ t ∈ frontier U ∧ γ '' (Icc 0 t \ {t}) ⊆ U := by
  let T : Set unitInterval := γ ⁻¹' Uᶜ
  have hTclosed : IsClosed T := hU.isClosed_compl.preimage hγ.continuous
  have hTne : T.Nonempty := ⟨1, h1⟩
  obtain ⟨t, htT, htmin⟩ := hTclosed.isCompact.exists_isMinOn hTne
    continuous_subtype_val.continuousOn
  have ht : γ t ∉ U := htT
  have ht0 : t ≠ 0 := by
    intro h
    exact ht (h ▸ h0)
  have hpos : (0 : unitInterval) < t := lt_of_le_of_ne (zero_le : (0 : unitInterval) ≤ t) (Ne.symm ht0)
  have hbefore : ∀ s : unitInterval, s < t → γ s ∈ U := by
    intro s hs
    by_contra hsU
    exact absurd (htmin hsU) (not_le.mpr hs)
  have htclosure : t ∈ closure (Iio t) := by
    rw [closure_Iio' (show (Iio t).Nonempty from ⟨0, hpos⟩)]
    exact mem_Iic.mpr le_rfl
  have hmem : γ t ∈ closure (γ '' Iio t) :=
    hγ.continuous.continuousWithinAt.mem_closure_image htclosure
  have hsub : γ '' Iio t ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    exact hbefore s hs
  refine ⟨t, ?_, ?_⟩
  · rw [hU.frontier_eq]
    exact ⟨closure_mono hsub hmem, ht⟩
  · rintro _ ⟨s, ⟨⟨-, hsle⟩, hstne⟩, rfl⟩
    exact hbefore s (lt_of_le_of_ne hsle hstne)

end DifferentialGeometry.Topology
