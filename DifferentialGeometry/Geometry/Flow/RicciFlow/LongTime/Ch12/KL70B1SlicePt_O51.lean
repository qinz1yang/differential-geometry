import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.MicroGlueSliceTransfer

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)

theorem mem_slice_terminalRegularOpen_O51 (s : RegularSlice F.observation) (y : s.stage.Carrier) :
    y ∈ ((sliceSlabR_O3 F s).restrictIncoming le_rfl (sliceSlabR_O3 F s).lt le_rfl).terminalRegularOpen := by
  change y ∈ ((sliceSlabR_O3 F s).restrictIncoming le_rfl (sliceSlabR_O3 F s).lt le_rfl).terminalRegularRegion
  rw [(sliceSlabR_O3 F s).terminalRegularRegion_eq_univ _]
  exact mem_univ _

theorem slice_flow_scalar_O51 (s : RegularSlice F.observation) (y : s.stage.Carrier) :
    (sliceSlabR_O3 F s).flow.scalar s.time y = metricScalarAt s.metric y := by
  change metricScalarAt ((sliceSlabR_O3 F s).flow.base.metric s.time) y = _
  rw [sliceSlabR_metric_time_O3 F s]
  rfl

theorem slice_endpoint_metric_O51 (s : RegularSlice F.observation) :
    ((sliceSlabR_O3 F s).endpointTerminalLimitMetric
        ((sliceHistoryR_O3 F s).stage (Fin.last (sliceHistoryR_O3 F s).eventCount))).metric =
      s.metric.restrictOpen
        ((sliceSlabR_O3 F s).restrictIncoming le_rfl (sliceSlabR_O3 F s).lt le_rfl).terminalRegularOpen := by
  change ((sliceSlabR_O3 F s).flow.base.metric s.time).restrictOpen _ = _
  rw [sliceSlabR_metric_time_O3 F s]
  rfl

end DifferentialGeometry.RicciFlow.LongTime
