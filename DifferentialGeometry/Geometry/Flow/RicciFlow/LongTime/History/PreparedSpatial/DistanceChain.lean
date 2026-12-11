module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.DistanceData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar
public import DifferentialGeometry.Topology.MetricSpace.TruncatedDistanceLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTowerInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain

public section


set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain
universe u

theorem observation_hasUniformDistanceScalar
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0}
    (S : PreparedSpatialChain pBase C P g)
    (hS : ∀ n, (S.state n).DistanceData Cdist) (n : ℕ) :
    ∀ i : Fin (S.observation n).history.eventCount,
      ((S.observation n).history.toHistory.event i).HasUniformDistanceScalar Cdist
 := by
  exact (S.state (n + 1)).history.hasUniformDistanceScalar_restrict
    (S.observationTime n) (hS (n + 1)).full

theorem tower_hasUniformDistanceScalar
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0}
    (S : PreparedSpatialChain pBase C P g)
    (hS : ∀ n, (S.state n).DistanceData Cdist) (n : ℕ) :
    ∀ i : Fin (S.tower.history n).eventCount,
      ((S.tower.history n).toHistory.event i).HasUniformDistanceScalar Cdist := by
  exact S.observation_hasUniformDistanceScalar hS n

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain
