module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCapCoreComponent
public import DifferentialGeometry.Topology.ThreeManifold.SphericalCappingBridge
public import DifferentialGeometry.Topology.ThreeManifold.CoreComponentGeometry
public import DifferentialGeometry.Topology.ThreeManifold.NestedBallRecapping
public import DifferentialGeometry.Topology.ThreeManifold.SphericalBoundaryBallHoles
public import DifferentialGeometry.Topology.ThreeManifold.SphericalBoundaryProjectiveHoles
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CapTopology.PuncturedCapClassification
import all DifferentialGeometry.Topology.Attachment.CappingComponents

@[expose] public section

noncomputable section

open Set Metric Manifold
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)
  {Ω : Set M.Carrier} (cap : Geometry.Neck.CapCore Ω) (outer : T.Boundary)
  (hfront : frontier Ω = range (T.boundarySphere outer))
  (s : Finset T.Boundary)
  (B : T.Boundary → PartialDiffeomorph Manifold.ThreeSpaceModel Manifold.ThreeSpaceModel ThreeSpace M.Carrier ∞)
  (hB : ∀ b ∈ s, closedBall (0 : ThreeSpace) 1 ⊆ (B b).source)
  (hinside : ∀ b ∈ s, B b '' closedBall (0 : ThreeSpace) 1 ⊆ interior Ω)
  (hdis : (s : Set T.Boundary).Pairwise (fun b c =>
    Disjoint (B b '' closedBall (0 : ThreeSpace) 1) (B c '' closedBall (0 : ThreeSpace) 1)))
  (hsphere : ∀ b ∈ s, B b '' sphere (0 : ThreeSpace) 1 = range (T.boundarySphere b))
  (x : T.core)
  (hcomponent : Ω \ ⋃ b ∈ s, B b '' ball (0 : ThreeSpace) 1 =
    (Subtype.val : T.core → M.Carrier) '' connectedComponent x)

include cap hfront hB hinside hdis hsphere hcomponent

end DifferentialGeometry.Topology.SphericalCapping

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

end DifferentialGeometry.Topology.SphericalCutCapTransition

