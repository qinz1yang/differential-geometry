import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Geometrization.RawHistory
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.StandardCertificates
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardCertificates
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.OrientedReconstruction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Geometrization.ObservedHistory
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedOrientedStage
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ObservationTower
import DifferentialGeometry.Topology.Manifold.ClosedOriented
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Statement

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

theorem geometrizes_of_raw_components
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : RawSurgery
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (b : ℝ) (hb : 0 ≤ b)
    (final : ComponentsGeometrize
      ((F.observation.observe b hb).stage
        (Fin.last (F.observation.observe b hb).eventCount)).toClosedOrientedManifold) :
    Geometrizes M :=
  geometrizes_of_raw_observation M F standardFactorEndpoints b hb final

theorem geometrizes_of_raw_empty
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : RawSurgery
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (b : ℝ) (hb : 0 ≤ b)
    (empty : IsEmpty ((F.observation.observe b hb).stage
      (Fin.last (F.observation.observe b hb).eventCount)).Carrier) : Geometrizes M :=
  geometrizes_of_raw_terminal M F standardFactorEndpoints b hb empty

theorem geometrizes_of_raw_late
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : RawSurgery
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (late : LateComponentSupply F.observation) : Geometrizes M :=
  geometrizes_of_raw_standard_late M F standardFactorEndpoints late

end DifferentialGeometry.Topology.ThreeManifold
