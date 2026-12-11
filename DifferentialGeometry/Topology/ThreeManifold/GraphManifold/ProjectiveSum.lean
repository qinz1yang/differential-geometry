module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ProjectiveLens
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem nonempty_rawGraphPresentation_smoothConnectedSum_projectiveThreeSpaceLift
    (M : ConnectedClosedOrientedManifold.{u} 3) (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M))
    (c₀ : OrientedBallChart M.toClosedOrientedManifold)
    (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier
      (smoothConnectedSum M projectiveThreeSpaceLift.{u} c₀ c
        boundaryAttachment).toConnectedClosedOrientedManifold)) := by
  obtain ⟨R⟩ := rawGraphPresentation_connectedSum M projectiveThreeSpaceLift.{u} G
    projectiveThreeSpaceLensRawGraphPresentation.{u}
  exact Geometrization.nonempty_rawGraphPresentation_of_carrierDiffeomorph R
    (fixedConnectedSumChartDiffeomorph M projectiveThreeSpaceLift.{u} c₀ c).symm

theorem nonempty_rawGraphPresentation_smoothConnectedSum_projectiveThreeSpaceLift_left
    (M : ConnectedClosedOrientedManifold.{u} 3) (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M))
    (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
    (c₀ : OrientedBallChart M.toClosedOrientedManifold) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier
      (smoothConnectedSum projectiveThreeSpaceLift.{u} M c c₀
        boundaryAttachment).toConnectedClosedOrientedManifold)) := by
  obtain ⟨R⟩ := rawGraphPresentation_connectedSum projectiveThreeSpaceLift.{u} M
    projectiveThreeSpaceLensRawGraphPresentation.{u} G
  exact Geometrization.nonempty_rawGraphPresentation_of_carrierDiffeomorph R
    (fixedConnectedSumChartDiffeomorph projectiveThreeSpaceLift.{u} M c c₀).symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
