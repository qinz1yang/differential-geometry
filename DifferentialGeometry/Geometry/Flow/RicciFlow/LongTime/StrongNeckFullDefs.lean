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

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

def crossingStrongEpsW : ℝ :=
  Classical.choose exists_ancient_pointed_flow_limit_with_survivor_maps_time_lipschitz_and_scalar_bound_of_spatially_canonical_before.{u}

theorem boundedAncientPointedFlowLimitAccuracy_pos : 0 < crossingStrongEpsW.{u} :=
  (Classical.choose_spec
    exists_ancient_pointed_flow_limit_with_survivor_maps_time_lipschitz_and_scalar_bound_of_spatially_canonical_before.{u}).1

end ObservedHistory

def εStrong : ℝ :=
  min coneAccuracy (min ObservedHistory.crossingStrongEpsW.{u}
    (min crossingNeckAccuracy.{u} crossingWindowNeckAccuracy.{u}))

theorem fullNeckAccuracy_pos : 0 < εStrong.{u} :=
  lt_min coneAccuracy_pos (lt_min ObservedHistory.boundedAncientPointedFlowLimitAccuracy_pos
    (lt_min crossingNeckAccuracy_pos crossingWindowNeckAccuracy_pos))

theorem fullNeckAccuracy_le_coneAccuracy : εStrong.{u} ≤ coneAccuracy :=
  min_le_left _ _

theorem fullNeckAccuracy_lt_one_hundredth : εStrong.{u} < 1 / 100 :=
  fullNeckAccuracy_le_coneAccuracy.trans_lt LongTime.coneAccuracy_lt

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
