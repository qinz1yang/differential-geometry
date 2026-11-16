module

public import DifferentialGeometry.Topology.Manifold.ConnectedInterior
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

theorem connectedSpace_pieceInterior_of_connectedSpace (Q : CompactCarrier.{u})
    (U : TopologicalSpace.Opens Q.Carrier) (hc : ConnectedSpace U) :
    ConnectedSpace (Q.pieceInterior U) := by
  have he : (Q.pieceInterior U : Set Q.Carrier) = Q.model.interior Q.Carrier ∩ U := by
    ext x
    exact and_comm
  apply isConnected_iff_connectedSpace.mp
  rw [he]
  have hp : IsPreconnected (U : Set Q.Carrier) :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨x, hx⟩ := (DifferentialGeometry.Topology.Manifold.dense_manifold_interior
    (I := Q.model) (M := U)).nonempty
  exact ⟨⟨x.val, Q.model.isInteriorPoint_iff_isInteriorPoint_val.mp hx, x.property⟩,
    DifferentialGeometry.Topology.Manifold.isPreconnected_manifold_interior_inter_open U hp⟩

theorem locallyConnectedSpace_carrier (Q : CompactCarrier.{u}) :
    LocallyConnectedSpace Q.Carrier := by
  let _ : LocallyPathConnectedSpace (range Q.model) :=
    Q.model.convex_range.locallyPathConnectedSpace
  let _ : LocallyConnectedSpace Q.kind.Space :=
    Q.model.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  exact ChartedSpace.locallyConnectedSpace Q.kind.Space Q.Carrier

def carrierComponentOpens (Q : CompactCarrier.{u}) (x : Q.Carrier) : TopologicalSpace.Opens Q.Carrier :=
  let _ : LocallyConnectedSpace Q.Carrier := locallyConnectedSpace_carrier Q
  ⟨connectedComponent x, isOpen_connectedComponent⟩

theorem nonempty_components_of_nonempty (Q : CompactCarrier.{u}) [Nonempty Q.Carrier] :
    Nonempty Q.Components := by
  let _ : LocallyConnectedSpace Q.Carrier := locallyConnectedSpace_carrier Q
  let e := Finite.equivFin (ConnectedComponents Q.Carrier)
  let rep : Fin (Nat.card (ConnectedComponents Q.Carrier)) → Q.Carrier := fun i =>
    (ConnectedComponents.surjective_coe (e.symm i)).choose
  have hrep : ∀ i, ((rep i : Q.Carrier) : ConnectedComponents Q.Carrier) = e.symm i := fun i =>
    (ConnectedComponents.surjective_coe (e.symm i)).choose_spec
  have hmem : ∀ x : Q.Carrier, x ∈ connectedComponent (rep (e x)) := by
    intro x
    have h : ((rep (e x) : Q.Carrier) : ConnectedComponents Q.Carrier) = x := by
      rw [hrep, Equiv.symm_apply_apply]
    exact connectedComponent_eq_iff_mem.mp (ConnectedComponents.coe_eq_coe.mp h).symm
  have hconn : ∀ i, ConnectedSpace (carrierComponentOpens Q (rep i)) := fun i =>
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  refine ⟨{
    count := Nat.card (ConnectedComponents Q.Carrier)
    count_pos := Nat.card_pos
    piece := fun i => carrierComponentOpens Q (rep i)
    closed := fun i => isClosed_connectedComponent
    connected := hconn
    disjoint := ?_
    covers := ?_
    interior_connected := fun i =>
      connectedSpace_pieceInterior_of_connectedSpace Q _ (hconn i) }⟩
  · intro i j hij
    change Disjoint (connectedComponent (rep i)) (connectedComponent (rep j))
    refine connectedComponent_disjoint fun h => hij ?_
    have h' : ((rep i : Q.Carrier) : ConnectedComponents Q.Carrier) = rep j :=
      ConnectedComponents.coe_eq_coe.mpr h
    rw [hrep, hrep] at h'
    exact e.symm.injective h'
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨e x, hmem x⟩

theorem Components.connectedComponent_subset_piece {Q : CompactCarrier.{u}} (D : Q.Components)
    (i : Fin D.count) {x : Q.Carrier} (hx : x ∈ (D.piece i : Set Q.Carrier)) :
    connectedComponent x ⊆ D.piece i :=
  (IsClopen.connectedComponent_subset ⟨D.closed i, (D.piece i).isOpen⟩ hx)

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier
