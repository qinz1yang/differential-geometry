module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedDiscardedLabels
public import DifferentialGeometry.Topology.Combinatorics.SigmaGet
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.TowerWidthReconstruction
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.OrientedReconstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ReconstructionExtinction

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

structure HistoryReconstruction (H : ObservedHistory.{u}) where
  completion : (i : Fin H.eventCount) → SmoothCutCapCompletion (H.event i).transition
  reconstruction : (i : Fin H.eventCount) → OrientedEventReconstruction
    (DifferentialGeometry.RicciFlow.Surgery.Topology.SphericalCutCapTransition.ofSmoothCutCapTransition
      (H.event i).transition (completion i))
  discarded : ∀ i : Fin H.eventCount,
    ComponentsGeometrize (H.event i).discarded.toClosedOrientedManifold
  cycles : ∀ (i : Fin H.eventCount) (w : (reconstruction i).data.Group),
    0 < (reconstruction i).data.sphereProducts w →
      Geometrizes (sphereTwoTimesCircleLift.ulift.{0, u})

namespace HistoryReconstruction
variable {H : ObservedHistory.{u}}

def initialOrientedDiffeomorph {P : OrientedThreeStage.{u}} {g : P.Metric}
    (A : InitialIdentification P g H) :
    ClosedOrientedManifold.OrientedDiffeomorph P.toClosedOrientedManifold
      (H.stage 0).toClosedOrientedManifold :=
  ⟨A.map, OrientedThreeStage.preservesOrientation_toClosedOrientedManifold A.positive⟩


def atZero (P : OrientedThreeStage.{u}) (g : P.Metric) :
    HistoryReconstruction (ObservedHistory.atZero P g) where
  completion i := Fin.elim0 i
  reconstruction i := Fin.elim0 i
  discarded i := Fin.elim0 i
  cycles i := Fin.elim0 i

end HistoryReconstruction

def ObservedTopologySupply {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) : Prop :=
  ∀ (b : ℝ) (hb : 0 ≤ b), Nonempty (HistoryReconstruction (T.observe b hb))

def LateComponentSupply {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) : Prop :=
  ∃ B : ℝ, ∀ (t : ℝ) (ht : 0 < t), B < t → t ∉ T.eventTimes →
    (T.observe t ht.le).time (Fin.last (T.observe t ht.le).eventCount) < t →
    Nonempty ((T.observe t ht.le).stage (Fin.last (T.observe t ht.le).eventCount)).Carrier →
    ComponentsGeometrize
      ((T.observe t ht.le).stage (Fin.last (T.observe t ht.le).eventCount)).toClosedOrientedManifold

end DifferentialGeometry.Topology.ThreeManifold
