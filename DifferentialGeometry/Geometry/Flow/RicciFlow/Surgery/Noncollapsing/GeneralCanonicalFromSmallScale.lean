module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.Continuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.UniformEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Pinching.ThroughSurgery
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.LocalUpperBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.Monotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialRegularBlock

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem general_noncollapsing_of_small_scale
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hsmall : SmallScaleNoncollapsingThroughSurgery P g) :
    NoncollapsingThroughSurgery P g :=
  noncollapsingThroughSurgery_of_reducedVolume_of_smallScale P g
    (historyReducedVolumeMonotone_holds.{u}) (historyReducedVolumeLocalUpperBound_holds.{u})
    (historyReducedVolumeInitialLowerBound_holds P g) hsmall

theorem general_strong_canonical_of_small_scale
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hsmall : SmallScaleNoncollapsingThroughSurgery P g) :
    CanonicalNeighborhoodsThroughSurgeryStrong P g :=
  canonicalNeighborhoodsThroughSurgeryStrong_of_leaves P g
    (pinchingThroughSurgery P g) (general_noncollapsing_of_small_scale P g hsmall)
    (canonical_neighborhood_continuation P g) (spatial_canonical_continuation P g)

end DifferentialGeometry.RicciFlow.Surgery
