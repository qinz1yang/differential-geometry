module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

open Set

namespace Topology

theorem eq_empty_of_isOpen_isCompact {N : Type*} [TopologicalSpace N] {C : Set (N × ℝ)}
    (hC : IsOpen C) (hK : IsCompact C) : C = ∅ := by
  rcases C.eq_empty_or_nonempty with h | hne
  · exact h
  · exfalso
    let D : Set ℝ := Prod.snd '' C
    have hDopen : IsOpen D := isOpenMap_snd C hC
    have hDclosed : IsClosed D := (hK.image continuous_snd).isClosed
    have hDne : D.Nonempty := hne.image Prod.snd
    have hDuniv : D = univ := IsClopen.eq_univ ⟨hDclosed, hDopen⟩ hDne
    have hcomp : IsCompact (univ : Set ℝ) := by
      rw [← hDuniv]
      exact hK.image continuous_snd
    exact noncompact_univ ℝ hcomp

end Topology
