module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.FineCutNeckSupplyStrongLeaf
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.UniformDebitSurgeryStepOfFineCutNeckSupplyStrong
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Neck.Cutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Pinching.ThroughSurgery

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem uniform_debit_surgery_step (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    UniformDebitSurgeryStepStrong P₀ g₀ :=
  uniformDebitSurgeryStepStrong_of_strongNecks_of_fineCutNeckSupplyStrong P₀ g₀
    (pinchingThroughSurgery P₀ g₀) (strong_necks_of_cutoff_class P₀ g₀)
    (fineCutNeckSupplyStrong_holds P₀ g₀)

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
