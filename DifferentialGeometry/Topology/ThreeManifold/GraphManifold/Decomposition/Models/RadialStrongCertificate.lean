module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProductCertificateLayers
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialLoopLayer
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialSeamFaceLink
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCarrier

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

def radialStrongCertificate : StrongCertificate carrier boundary :=
  strongCertificateOfLayersWithCorners radialPrepared radialSafe radialAdapted radialVertices
    radialVertexLink radialPorts radialSeams radialFaces radialSeamFaceLink
    radialHandleEnds radial_rimRegionLayer radialLoopLayer

theorem radialStrongCertificate_rimProduct : radialStrongCertificate.val.RimProduct :=
  radialStrongCertificate.property

theorem radialStrongCertificate_counts :
    radialStrongCertificate.val.vertexCount = 2 ∧
    radialStrongCertificate.val.handleCount = 0 ∧
    radialStrongCertificate.val.edgeCircleCount = 1 ∧
    radialStrongCertificate.val.torusSeamCount = 1 ∧
    radialStrongCertificate.val.sphereSeamCount = 0 ∧
    radialStrongCertificate.val.arcFaceCount = 0 ∧
    radialStrongCertificate.val.loopFaceCount = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem radial_rawGraphPresentation_or_empty_boundary_sectional_nonneg :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation carrier) ∨
      (carrier.model.boundary carrier.Carrier = ∅ ∧
        ∃ g : SmoothRiemannianMetric carrier.model carrier.Carrier,
          DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g 0) :=
  GraphManifold.exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct
    carrier radialStrongCertificate.val radialStrongCertificate.property

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
