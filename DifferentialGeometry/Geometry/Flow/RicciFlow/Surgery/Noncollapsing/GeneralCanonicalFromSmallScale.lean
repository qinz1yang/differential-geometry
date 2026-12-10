module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.Continuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.UniformEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Pinching.ThroughSurgery
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.LocalUpperBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.Monotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialRegularBlock

public section

set_option autoImplicit false
noncomputable section
open scoped Manifold
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem general_noncollapsing_of_small_scale
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hsmall : Noncollapsing.SmallScaleNoncollapsingThroughSurgery P g) :
    NoncollapsingThroughSurgery P g :=
  Noncollapsing.noncollapsingThroughSurgery_of_reducedVolume_of_smallScale P g
    (ReducedVolume.historyReducedVolumeMonotone_holds.{u}) (ReducedVolume.historyReducedVolumeLocalUpperBound_holds.{u})
    (historyReducedVolumeInitialLowerBound_holds P g) hsmall

theorem general_strong_canonical_of_small_scale
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hsmall : Noncollapsing.SmallScaleNoncollapsingThroughSurgery P g) :
    CanonicalNeighborhood.CanonicalNeighborhoodsThroughSurgeryStrong P g :=
  CanonicalNeighborhood.canonicalNeighborhoodsThroughSurgeryStrong_of_leaves P g
    (Pinching.pinchingThroughSurgery P g) (general_noncollapsing_of_small_scale P g hsmall)
    (CanonicalNeighborhood.canonical_neighborhood_continuation P g) (CanonicalNeighborhood.spatial_canonical_continuation P g)

end DifferentialGeometry.RicciFlow.Surgery
