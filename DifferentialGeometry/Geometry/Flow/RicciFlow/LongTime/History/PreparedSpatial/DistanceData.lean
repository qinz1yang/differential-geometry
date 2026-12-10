module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedDistanceDataPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.LongTime.History
universe u

def ClosedBirthPreparedClass.HasDistanceExtension
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {B : ℝ}
    (K : ClosedBirthPreparedClass pBase C P g B) (Cdist : ℝ≥0) : Prop :=
    Surgery.PreparedGeometricObservationExtensionWithDistance Cdist P g B
      K.epsilonClass K.kappaClass K.parameters K.deltaBound K.radiusBound

structure PreparedSpatialState.DistanceData
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {E B : ℝ}
    (S : PreparedSpatialState pBase C P g E B) (Cdist : ℝ≥0) : Prop where
  full : ∀ i : Fin S.history.eventCount,
    (S.history.toHistory.event i).HasUniformDistanceScalar Cdist
  native : ∀ i : Fin S.native.eventCount,
    (S.native.toHistory.event i).HasUniformDistanceScalar Cdist
  extension : S.prepared.HasDistanceExtension Cdist

end DifferentialGeometry.RicciFlow.LongTime.History
