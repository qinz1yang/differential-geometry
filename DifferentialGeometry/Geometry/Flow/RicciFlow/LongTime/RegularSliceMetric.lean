import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)

theorem mem_slice_terminalRegularOpen (s : RegularSlice F.observation) (y : s.stage.Carrier) :
    y ∈ ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl).terminalRegularOpen := by
  change y ∈ ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl).terminalRegularRegion
  rw [(sliceSlab F s).terminalRegularRegion_eq_univ _]
  exact mem_univ _

theorem slice_flow_scalar (s : RegularSlice F.observation) (y : s.stage.Carrier) :
    (sliceSlab F s).flow.scalar s.time y = metricScalarAt s.metric y := by
  change metricScalarAt ((sliceSlab F s).flow.base.metric s.time) y = _
  rw [sliceSlab_metric_time F s]
  rfl

theorem endpointTerminalLimitMetric_eq_restrictOpen (s : RegularSlice F.observation) :
    ((sliceSlab F s).endpointTerminalLimitMetric
        ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))).metric =
      s.metric.restrictOpen
        ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl).terminalRegularOpen := by
  change ((sliceSlab F s).flow.base.metric s.time).restrictOpen _ = _
  rw [sliceSlab_metric_time F s]
  rfl

end DifferentialGeometry.RicciFlow.LongTime
