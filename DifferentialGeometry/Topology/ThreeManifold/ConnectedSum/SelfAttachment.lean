module

public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.ConnectedSum

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.ThreeManifold

abbrev SelfAttachment.E3 := EuclideanSpace ℝ (Fin 3)

theorem exists_orientedDiffeomorph_selfAttachment_connectedSum_sphereProduct
    (N : ConnectedClosedOrientedManifold 3)
    (B0 B1 : OrientedBallChart N.toClosedOrientedManifold)
    (hdisj : Disjoint (B0.chart '' closedBall (0 : SelfAttachment.E3) 2)
      (B1.chart '' closedBall (0 : SelfAttachment.E3) 2)) :
    ∃ S : SmoothSelfAttachment B0 B1 hdisj boundaryAttachment,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        S.toConnectedClosedOrientedManifold.toClosedOrientedManifold
        (connectedSum N sphereTwoTimesCircleLift).toClosedOrientedManifold) :=
  exists_smoothSelfAttachment_orientedDiffeomorph N B0 B1 hdisj

end DifferentialGeometry.Topology.ThreeManifold
