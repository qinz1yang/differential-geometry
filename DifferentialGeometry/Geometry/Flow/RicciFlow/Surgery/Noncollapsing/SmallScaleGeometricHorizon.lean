import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.FiniteGeometricHorizon
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.GeneralCanonicalFromSmallScale
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open scoped Manifold
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem finite_geometric_horizon_of_small_scale
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hsmall : SmallScaleNoncollapsingThroughSurgery P g) (B : ℝ) (hB : 0 < B) :
    ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
      (p : CutoffParameters), K.horizon = B ∧
      (InitialIdentification.atZero P g).IsPrefixOf A ∧
      Nonempty (∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      ∀ i : Fin K.eventCount,
        DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry (K.coreEvent i).toMetricCutCapEvent :=
  finite_geometric_horizon P g (general_strong_canonical_of_small_scale P g hsmall) B hB

end DifferentialGeometry.RicciFlow.Surgery
