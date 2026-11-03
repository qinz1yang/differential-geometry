module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Topology.Connected.FiniteComponents

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {H : Type*} [TopologicalSpace H] [T2Space H] {N : ℕ} {pc : Fin N → Set H}

theorem isClosed_otherPieces (hcpt : ∀ i, IsCompact (pc i)) (i : Fin N) :
    IsClosed (⋃ j ∈ ({i}ᶜ : Set (Fin N)), pc j) :=
  (Set.toFinite _).isClosed_biUnion fun j _ => (hcpt j).isClosed

theorem connectedComponentIn_arcPiece (hcpt : ∀ i, IsCompact (pc i))
    (hpre : ∀ i, IsPreconnected (pc i)) (hdisj : Pairwise fun i j => Disjoint (pc i) (pc j))
    {i : Fin N} {x : H} (hx : x ∈ pc i) : connectedComponentIn (⋃ j, pc j) x = pc i := by
  exact DifferentialGeometry.Topology.connectedComponentIn_iUnion_of_isCompact_isPreconnected
    hcpt hpre hdisj hx

def arcPieceComponentEquiv (hcpt : ∀ i, IsCompact (pc i))
    (hpre : ∀ i, IsPreconnected (pc i)) (hne : ∀ i, (pc i).Nonempty)
    (hdisj : Pairwise fun i j => Disjoint (pc i) (pc j)) :
    Fin N ≃ Component (⋃ j, pc j) :=
  Equiv.ofBijective
    (fun i => ⟨pc i, (hne i).some, mem_iUnion.mpr ⟨i, (hne i).some_mem⟩,
      (connectedComponentIn_arcPiece hcpt hpre hdisj (hne i).some_mem).symm⟩)
    ⟨fun i i' h => by
      by_contra hne'
      have h' : pc i = pc i' := congrArg Subtype.val h
      have hd : Disjoint (pc i) (pc i') := hdisj hne'
      rw [← h'] at hd
      obtain ⟨z, hz⟩ := hne i
      exact Set.disjoint_left.mp hd hz hz,
    fun C => by
      obtain ⟨C, x, hx, rfl⟩ := C
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨i, Subtype.ext (connectedComponentIn_arcPiece hcpt hpre hdisj hi).symm⟩⟩

theorem arcPieceComponentEquiv_val (hcpt : ∀ i, IsCompact (pc i))
    (hpre : ∀ i, IsPreconnected (pc i)) (hne : ∀ i, (pc i).Nonempty)
    (hdisj : Pairwise fun i j => Disjoint (pc i) (pc j)) (i : Fin N) :
    (arcPieceComponentEquiv hcpt hpre hne hdisj i).1 = pc i :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
