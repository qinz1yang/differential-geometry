module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecCertCircle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)
  (c : Fin D.sphereSeamCount) (X : SphereCutCapped W (D.sphereSeam c) E) (DQ : X.Q.Components)
  (i : Fin DQ.count)

theorem region_toComponent_liftCircleRegion :
    ((D.liftCircleRegion c X).toComponent DQ i).region =
      Subtype.val ⁻¹' (X.transport '' D.circ.region) := by
  rw [CircleRegion.region_toComponent, region_liftCircleRegion]

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
