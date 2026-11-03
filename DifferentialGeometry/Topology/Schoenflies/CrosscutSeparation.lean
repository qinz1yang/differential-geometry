module

public import DifferentialGeometry.External.Schoenflies.GeneralCrosscut
public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.Schoenflies

open DifferentialGeometry.Topology.PiecewiseLinear

theorem disjoint_isPLBall_of_isCrosscut_of_subset_interior
    {P A Q : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)}
    (h : Schoenflies.IsCrosscut (frontier P) A p q)
    (hQ : IsPLBall 2 Q) (hQP : Q ⊆ interior P)
    (hdisjoint : Disjoint A (frontier Q)) : Disjoint A Q := by
  have hcover : A ⊆ interior Q ∪ Qᶜ := by
    intro x hxA
    by_cases hxQ : x ∈ Q
    · exact Or.inl ((mem_interior_iff_notMem_frontier hxQ).mpr
        (Set.disjoint_left.mp hdisjoint hxA))
    · exact Or.inr hxQ
  have hsplit := IsPreconnected.subset_or_subset isOpen_interior
    hQ.isPolyhedron.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover
    h.arc.isArc.isConnected.isPreconnected
  rcases hsplit with hAin | hAout
  · exact (h.left_mem.2 (hQP (interior_subset (hAin h.arc.left_mem)))).elim
  · exact Set.disjoint_left.mpr fun x hxA hxQ => hAout hxA hxQ

end DifferentialGeometry.Topology.Schoenflies
