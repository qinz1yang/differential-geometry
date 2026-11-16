module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

theorem stageMetric_castSucc (H : ObservedHistory.{u}) (i : Fin H.eventCount) :
    H.stageMetric i.castSucc = (H.event i).incoming.flow.base.metric := by
  unfold ObservedHistory.stageMetric
  rw [Fin.lastCases_castSucc]

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
