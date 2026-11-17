module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.stageMetric_last_restrict (K : RetainedCoreHistory.{u})
    (hfin : K.time (Fin.last K.eventCount) < K.horizon) (v : ℝ) :
    K.toHistory.stageMetric (Fin.last K.eventCount) v =
      ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.base.metric v := by
  rw [ObservedHistory.stageMetric_last_of_lt (H := K.toHistory) (h := hfin) v]
  rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology
