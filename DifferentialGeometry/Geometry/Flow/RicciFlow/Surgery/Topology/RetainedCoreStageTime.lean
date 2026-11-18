module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

theorem activeStage_eq_succ_of_time (K : RetainedCoreHistory.{u})
    (i : Fin K.eventCount) (a : Icc (0 : ℝ) K.toHistory.horizon) (ha : (a : ℝ) = K.time i.succ) :
    K.toHistory.activeStage a = i.succ := by
  refine ObservedHistory.activeStage_eq_of_maximal K.toHistory a i.succ ha.symm.le fun k' hk' => ?_
  have h : K.time k' ≤ K.time i.succ := ha ▸ hk'
  exact K.time_strictMono.le_iff_le.mp h

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
