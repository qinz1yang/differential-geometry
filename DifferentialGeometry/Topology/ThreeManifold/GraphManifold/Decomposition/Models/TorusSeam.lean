module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Seams
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensCarrierProductModel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def standardTorusSeam : TorusSeam (Geometrization.carrier sphereTwoTimesCircleLift) where
  collar := productCarrierSeam
  source_eq := productCarrierSeam_source
  target_interior := fun _ _ => BoundarylessManifold.isInteriorPoint

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
