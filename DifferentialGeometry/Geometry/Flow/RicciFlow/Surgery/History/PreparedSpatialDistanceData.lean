import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStatePort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedDistanceDataPort
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

def ClosedBirthPreparedClass.HasDistanceExtension
    {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {B : ℝ}
    (K : ClosedBirthPreparedClass pBase C P g B) (Cdist : ℝ≥0) : Prop :=
    PreparedGeometricObservationExtensionWithDistance Cdist P g B
      K.epsilonClass K.kappaClass K.parameters K.deltaBound K.radiusBound

structure PreparedSpatialState.DistanceData
    {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {E B : ℝ}
    (S : PreparedSpatialState pBase C P g E B) (Cdist : ℝ≥0) : Prop where
  full : ∀ i : Fin S.history.eventCount,
    (S.history.toHistory.event i).HasUniformDistanceScalar Cdist
  native : ∀ i : Fin S.native.eventCount,
    (S.native.toHistory.event i).HasUniformDistanceScalar Cdist
  extension : S.prepared.HasDistanceExtension Cdist

end DifferentialGeometry.RicciFlow.Surgery
