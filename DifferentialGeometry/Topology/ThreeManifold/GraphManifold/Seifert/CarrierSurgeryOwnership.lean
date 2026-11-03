module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Presentation
public import DifferentialGeometry.Topology.Connected.OpenPartition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff

universe u v

namespace DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.Components

variable {C : CompactCarrier.{u}} (D : C.Components)

theorem exists_unique_owner {M : Type v} [TopologicalSpace M] [ConnectedSpace M]
    (f : M → C.Carrier) (hf : Continuous f) :
    ∃! i : Fin D.count, range f ⊆ D.piece i :=
  exists_unique_component_of_continuous (fun i : Fin D.count => (D.piece i : Set C.Carrier))
    (fun i => (D.piece i).isOpen) D.disjoint D.covers f hf

theorem exists_owner {M : Type v} [TopologicalSpace M] [ConnectedSpace M]
    (f : M → C.Carrier) (hf : Continuous f) :
    ∃ i : Fin D.count, range f ⊆ D.piece i :=
  (D.exists_unique_owner f hf).exists

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.Components

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori

variable {C : CompactCarrier.{u}} {n : ℕ} (T : BoundaryTori C n)

theorem exists_unique_owner (D : C.Components) (j : Fin n) :
    ∃! i : Fin D.count, range (T.torusMap j) ⊆ D.piece i :=
  D.exists_unique_owner (T.torusMap j) (T.torusMap_smooth j).continuous

theorem exists_owner (D : C.Components) (j : Fin n) :
    ∃ i : Fin D.count, range (T.torusMap j) ⊆ D.piece i :=
  (T.exists_unique_owner D j).exists

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori
