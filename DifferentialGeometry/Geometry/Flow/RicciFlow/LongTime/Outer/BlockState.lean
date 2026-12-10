module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs

public section

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

abbrev BlockState (pBase : CutoffParameters) (C : ClosedBirthConstants)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (j : ℕ) : Type _ :=
  History.PreparedSpatialState pBase C P g (preparedSpatialHorizon j) ((3 : ℝ) ^ j)

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

@[expose]
def TimeDerivativeControl {j : ℕ} (X : BlockState pBase C P g j) : Prop :=
  ∀ (k : Fin (X.history.eventCount + 1)) (y : (X.history.stage k).Carrier) (s : ℝ),
    s ∈ Ioo (X.history.time k) (X.history.toHistory.stageEndTime k) →
    (X.radius ^ 2)⁻¹ < metricScalarAt (X.history.toHistory.stageMetric k s) y →
    |derivWithin (fun v => metricScalarAt (X.history.toHistory.stageMetric k v) y)
      (Iic s) s| ≤ C.Ctime * metricScalarAt (X.history.toHistory.stageMetric k s) y ^ 2

end DifferentialGeometry.RicciFlow.LongTime
