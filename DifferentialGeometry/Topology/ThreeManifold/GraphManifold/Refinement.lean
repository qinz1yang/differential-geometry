module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold
universe u

def isHyperbolicInteriorGeometry {C : CompactCarrier.{u}}
    {U : TopologicalSpace.Opens C.Carrier} (g : C.InteriorGeometry U) : Prop :=
  letI := Manifold.interiorChartedSpace C.model ∞ (M := C.pieceInterior U)
  letI := Manifold.interiorIsManifold C.model ∞ (M := C.pieceInterior U)
  g.model = .hyperbolic

inductive HyperbolicOrGraph (C : CompactCarrier.{u}) (D : C.Components)
    (i : Fin D.count)
  | hyperbolic (geometry : C.InteriorGeometry (D.piece i))
      (model_eq : isHyperbolicInteriorGeometry geometry)
  | graph (presentation : Geometrization.GraphPresentation.RawGraphPresentation (componentCarrier C D i))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
