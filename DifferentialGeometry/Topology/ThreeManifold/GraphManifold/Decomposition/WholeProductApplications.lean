module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalToGlobal
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Collapse
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

theorem connectedSpace_of_productDiffeomorph
    (e : annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier) :
    ConnectedSpace W.Carrier :=
  e.toHomeomorph.connectedSpace_iff.mp (connectedSpace_productSet (Or.inl rfl))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
