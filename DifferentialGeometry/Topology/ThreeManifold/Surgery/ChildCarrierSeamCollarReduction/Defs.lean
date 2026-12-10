module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCarrierCoreCapCoverFrontier
public import DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

universe u



variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

noncomputable def childSeamSphere (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, SmoothCutCapTransition.ChildCarrier c) :=
  (E.childCoreInclusion c).comp (E.childCapSeam c b)

def seamSphereSmoothlyEmbedded (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    Prop :=
  letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).charts
  letI : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (SmoothCutCapTransition.ChildCarrier c) := (Q.component c).smooth
  IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => E.childSeamSphere c b y

def childCoreCapCover : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
      (∀ b : E.ChildCapBoundary c,
        Nonempty (DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar
          fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => E.childSeamSphere c b y)) →
        Nonempty (E.ChildCarrierCoreCapCover c)



end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
