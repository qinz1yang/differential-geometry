module

public import DifferentialGeometry.Topology.Homeomorph.SubsetImage

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_continuousOn_collapse_of_isCompact {M E : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace E] [T2Space E] {c : OpenPartialHomeomorph M E} {Hs Obs Mk : Set M} {Y : Set E}
    {p : M} (hY : IsCompact Y) (hYt : Y ⊆ c.target)
    (hYfr : c.symm '' frontier Y ⊆ Obs) (hYH : Disjoint (c.symm '' Y) (frontier Hs))
    (hMk : Disjoint Mk (c.symm '' Y)) (hp : p ∈ frontier Hs) (hHs : IsClosed Hs)
    (hObsH : Disjoint Obs (frontier Hs)) :
    ∃ r : M → M, ContinuousOn r (Hs \ Obs) ∧
      MapsTo r (Hs \ Obs) (Hs \ (Obs ∪ c.symm '' Y)) ∧
      (∀ z ∈ frontier Hs, r z = z) ∧ (∀ y ∈ Mk, r y = y) ∧
      ∀ y ∈ Hs \ Obs, y ∉ c.symm '' Y → r y = y := by
  classical
  set Pk := c.symm '' Y with hPkdef
  have hPkc : IsClosed Pk := (hY.image_of_continuousOn (c.continuousOn_symm.mono hYt)).isClosed
  have hPkfr : frontier Pk ⊆ Obs := by
    rw [hPkdef, ← c.symm.image_frontier_of_isCompact hY hYt]
    exact hYfr
  set r : M → M := fun y => if y ∈ Pk then p else y with hrdef
  have hpPk : p ∉ Pk := fun h => Set.disjoint_left.mp hYH h hp
  have hpObs : p ∉ Obs := fun h => Set.disjoint_left.mp hObsH h hp
  have hpH : p ∈ Hs := hHs.frontier_subset hp
  refine ⟨r, ?_, ?_, fun z hz => ?_, fun y hy => ?_, fun y _ hy => ?_⟩
  · intro x hx
    by_cases hxP : x ∈ Pk
    · have hxI : x ∈ interior Pk := by
        by_contra hxI
        exact hx.2 (hPkfr ⟨subset_closure hxP, hxI⟩)
      have hxU : interior Pk ∈ 𝓝[Hs \ Obs] x :=
        mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hxI)
      refine (continuousWithinAt_const (b := p)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hxU] with y hy
        simp only [hrdef, ite_eq_left (interior_subset hy)]
      · simp only [hrdef, ite_eq_left hxP]
    · have hxU : Pkᶜ ∈ 𝓝[Hs \ Obs] x :=
        mem_nhdsWithin_of_mem_nhds (hPkc.isOpen_compl.mem_nhds hxP)
      refine continuousWithinAt_id.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hxU] with y hy
        simp only [hrdef, ite_eq_right hy, id]
      · simp only [hrdef, ite_eq_right hxP, id]
  · intro y hy
    by_cases hyP : y ∈ Pk
    · simp only [hrdef, ite_eq_left hyP]
      exact ⟨hpH, fun h => h.elim hpObs hpPk⟩
    · simp only [hrdef, ite_eq_right hyP]
      exact ⟨hy.1, fun h => h.elim hy.2 hyP⟩
  · have hzP : z ∉ Pk := fun h => Set.disjoint_left.mp hYH h hz
    simp only [hrdef, ite_eq_right hzP]
  · have hyP : y ∉ Pk := fun h => Set.disjoint_left.mp hMk hy h
    simp only [hrdef, ite_eq_right hyP]
  · simp only [hrdef, ite_eq_right hy]

end DifferentialGeometry.Topology
