module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MixedBoundary

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

structure TorusSeam (W : CompactCarrier.{u}) where
  collar : PartialDiffeomorph signedCollarModel W.model (Torus × ℝ) W.Carrier ∞
  source_eq : collar.source = signedCollarSource
  target_interior : collar.target ⊆ W.interior

structure SphereSeam (W : CompactCarrier.{u}) where
  collar : PartialDiffeomorph sphereSignedCollarModel W.model
    (ClosureSphere.{u} × ℝ) W.Carrier ∞
  source_eq : collar.source = sphereSignedCollarSource
  target_interior : collar.target ⊆ W.interior

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
