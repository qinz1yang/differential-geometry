module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ObservationTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Metric.Scaling

public section

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

structure RegularSlice {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) where
  time : ℝ
  positive : 0 < time
  regular : time ∉ T.eventTimes
  preceding : (T.observe time positive.le).time
    (Fin.last (T.observe time positive.le).eventCount) < time

namespace RegularSlice
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {T : ObservationTower P g}

abbrev history (s : RegularSlice T) : ObservedHistory := T.observe s.time s.positive.le

abbrev stage (s : RegularSlice T) : OrientedThreeStage :=
  s.history.stage (Fin.last s.history.eventCount)

@[expose] def metric (s : RegularSlice T) : s.stage.Metric :=
  s.history.stageMetric (Fin.last s.history.eventCount) s.time

@[expose] def normalizedMetric (s : RegularSlice T) : s.stage.Metric :=
  scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) s.metric

end RegularSlice

end DifferentialGeometry.RicciFlow.LongTime
