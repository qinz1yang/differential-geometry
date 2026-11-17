module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.Connected.OpenPartition

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

universe u v

theorem Components.exists_unique_owner {C : CompactCarrier.{u}} (D : C.Components) {M : Type v}
    [TopologicalSpace M] [ConnectedSpace M] (f : M → C.Carrier) (hf : Continuous f) :
    ∃! i : Fin D.count, range f ⊆ D.piece i :=
  exists_unique_component_of_continuous (fun i : Fin D.count => (D.piece i : Set C.Carrier))
    (fun i => (D.piece i).isOpen) D.disjoint D.covers f hf

theorem Components.interior_nonempty {C : CompactCarrier.{u}} (D : C.Components) :
    Nonempty C.interior := by
  let i : Fin D.count := ⟨0, D.count_pos⟩
  let := D.interior_connected i
  let x : C.pieceInterior (D.piece i) := Classical.choice inferInstance
  exact ⟨⟨x.val, x.property.2⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier
