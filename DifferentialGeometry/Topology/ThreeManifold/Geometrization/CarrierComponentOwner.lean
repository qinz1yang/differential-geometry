module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.Connected.OpenPartition

public section

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v

theorem exists_unique_owner {C : CompactCarrier.{u}} (D : C.Components) {M : Type v}
    [TopologicalSpace M] [ConnectedSpace M] (f : M → C.Carrier) (hf : Continuous f) :
    ∃! i : Fin D.count, range f ⊆ D.piece i :=
  exists_unique_component_of_continuous (fun i : Fin D.count => (D.piece i : Set C.Carrier))
    (fun i => (D.piece i).isOpen) D.disjoint D.covers f hf

end DifferentialGeometry.Topology.ThreeManifold
