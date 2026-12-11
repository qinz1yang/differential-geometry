module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingMaximalWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitScalarBound
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricFamilyShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitShiftedTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitNeckAlternatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionLocalLimitDepthSchedule
public import DifferentialGeometry.Geometry.Neck.ScalarBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBoundedCurvature

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.crossingStrongEpsW : ℝ :=
  Classical.choose EventData.ObservedHistory.exists_ancient_pointed_flow_limit_with_survivor_maps_time_lipschitz_and_scalar_bound_of_spatially_canonical_before.{u}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.boundedAncientPointedFlowLimitAccuracy_pos : 0 < EventData.ObservedHistory.crossingStrongEpsW.{u} :=
  (Classical.choose_spec
    EventData.ObservedHistory.exists_ancient_pointed_flow_limit_with_survivor_maps_time_lipschitz_and_scalar_bound_of_spatially_canonical_before.{u}).1

end ObservedHistory

def εStrong : ℝ :=
  min Surgery.Topology.coneAccuracy (min EventData.ObservedHistory.crossingStrongEpsW.{u}
    (min Surgery.Topology.crossingNeckAccuracy.{u} Surgery.Topology.crossingWindowNeckAccuracy.{u}))

theorem fullNeckAccuracy_pos : 0 < εStrong.{u} :=
  lt_min Surgery.Topology.coneAccuracy_pos (lt_min EventData.ObservedHistory.boundedAncientPointedFlowLimitAccuracy_pos
    (lt_min Surgery.Topology.crossingNeckAccuracy_pos Surgery.Topology.crossingWindowNeckAccuracy_pos))

theorem fullNeckAccuracy_le_coneAccuracy : εStrong.{u} ≤ Surgery.Topology.coneAccuracy :=
  min_le_left _ _

theorem fullNeckAccuracy_lt_one_hundredth : εStrong.{u} < 1 / 100 :=
  fullNeckAccuracy_le_coneAccuracy.trans_lt LongTime.coneAccuracy_lt

end DifferentialGeometry.RicciFlow.LongTime

end
