module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.CarrierComponentOwner
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.CarrierComponents
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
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

theorem exists_owner {M : Type v} [TopologicalSpace M] [ConnectedSpace M]
    (f : M → C.Carrier) (hf : Continuous f) :
    ∃ i : Fin D.count, range f ⊆ D.piece i :=
  (DifferentialGeometry.Topology.ThreeManifold.exists_unique_owner D f hf).exists

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.Components
