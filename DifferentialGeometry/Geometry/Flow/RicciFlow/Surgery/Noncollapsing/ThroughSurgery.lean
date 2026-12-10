module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.LocalUpperBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.Monotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialRegularBlock
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SmallScaleNoncollapsingThroughSurgery

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Noncollapsing
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem noncollapsing_through_surgery (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    [SimplyConnectedSpace P₀.Carrier] (g₀ : P₀.Metric) :
    Surgery.Topology.NoncollapsingThroughSurgery P₀ g₀ :=
  noncollapsingThroughSurgery_of_reducedVolume_of_smallScale P₀ g₀
    (ReducedVolume.historyReducedVolumeMonotone_holds.{u}) (ReducedVolume.historyReducedVolumeLocalUpperBound_holds.{u})
    (Surgery.Topology.historyReducedVolumeInitialLowerBound_holds P₀ g₀)
    (Surgery.Topology.smallScaleNoncollapsingThroughSurgery_of_simplyConnectedSpace P₀ g₀)

end DifferentialGeometry.RicciFlow.Surgery.Noncollapsing

end
