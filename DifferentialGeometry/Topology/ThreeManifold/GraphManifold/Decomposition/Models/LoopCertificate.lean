module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProductCertificate
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopArcLayer

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Decomposition

def loopCertificate : DecompositionCertificate
    (Geometrization.carrier standardThreeSphereLift.{0})
    (Geometrization.GraphPresentation.BoundaryTori.empty (Geometrization.carrier standardThreeSphereLift.{0})) :=
  ofLayers loopVertexLayer loopEdgeLayer loopCircleRegionData loopPortLayer loopSeamLayer
    loopFaceLayer loopHandleEndLayer loopRimChartLayer loopArcLayer loopCoverLayer loopVerticalLayer
    loopRimRegionLayer loopProtectionLayer

theorem loopCertificate_rimProduct : loopCertificate.RimProduct := by
  intro _h b
  exact standardLoopBallHandleCycle_rimProduct ⟨0,standardLoopBallHandleCycle.len_pos⟩ b

def loopStrongCertificate : StrongCertificate
    (Geometrization.carrier standardThreeSphereLift.{0})
    (Geometrization.GraphPresentation.BoundaryTori.empty (Geometrization.carrier standardThreeSphereLift.{0})) :=
  ⟨loopCertificate,loopCertificate_rimProduct⟩

def loopStrongClosedCertificate :
    StrongClosedCertificate (Geometrization.carrier standardThreeSphereLift.{0}) :=
  loopStrongCertificate.toClosed

def loopClosedCertificate :
    ClosedDecompositionCertificate (Geometrization.carrier standardThreeSphereLift.{0}) :=
  loopStrongClosedCertificate.toClosedCertificate

theorem loopCertificate_counts :
    loopCertificate.vertexCount = 2 ∧ loopCertificate.handleCount = 1 ∧
    loopCertificate.faceCount = 2 ∧ loopCertificate.arcFaceCount = 1 ∧
    loopCertificate.loopFaceCount = 1 ∧ loopCertificate.circ.cornerCount = 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem loopCertificate_noSeams :
    loopCertificate.torusSeamCount = 0 ∧ loopCertificate.sphereSeamCount = 0 ∧
    loopCertificate.edgeCircleCount = 0 :=
  ⟨rfl,rfl,rfl⟩

theorem loopCertificate_nonemptyHandle : Nonempty (Fin loopCertificate.handleCount) :=
  ⟨(0 : Fin 1)⟩

theorem loopStrongCertificate_same : loopStrongCertificate.val =
    loopCertificate := rfl

theorem loopClosedCertificate_same :
    loopClosedCertificate.cert = loopCertificate := rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
