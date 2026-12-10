module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CoreCompatibleExtinctionTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EmptyHistory
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreEvent

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem coreCompatibility (E : RetainedCoreEvent P Q a s) :
    E.toMetricCutCapEvent.coreCompatibility :=
  E.transition.isOpenCoreSubmanifold_retainedCore

theorem coreInclusion_isSmoothEmbedding (E : RetainedCoreEvent P Q a s) :
    letI : ChartedSpace (EuclideanHalfSpace 3) E.toMetricCutCapEvent.old :=
      E.toMetricCutCapEvent.oldCharts
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun x : E.toMetricCutCapEvent.old =>
        E.transition.trace.capping.coreInclusion x.1) :=
  E.toMetricCutCapEvent.coreInclusion_isSmoothEmbedding_of_coreCompatibility
    E.coreCompatibility

end RetainedCoreEvent

namespace RetainedCoreHistory

@[simp] theorem toHistory_eventCount (H : RetainedCoreHistory.{u}) :
    H.toHistory.eventCount = H.eventCount := rfl

@[simp] theorem toHistory_event (H : RetainedCoreHistory.{u}) (i : Fin H.eventCount) :
    H.toHistory.event i = (H.coreEvent i).toMetricCutCapEvent := rfl

end RetainedCoreHistory

namespace RetainedCoreObservationTower

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : RetainedCoreObservationTower P g)

theorem hasCoreCompatibleEvents_toObservationTower :
    hasCoreCompatibleEvents T.toObservationTower := by
  intro b hb i
  simp only [ObservationTower.observe, ObservationTower.atIndex]
  rw [eq_of_heq (EventData.ObservedHistory.restrict_event _ _ i)]
  exact RetainedCoreEvent.coreCompatibility ((T.history (Nat.ceil b)).coreEvent _)

end RetainedCoreObservationTower

namespace RetainedCoreHistory

@[simp] theorem emptyExtension_horizon (H : RetainedCoreHistory.{u})
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) : (H.emptyExtension B hB).horizon = B := rfl

end RetainedCoreHistory

namespace RetainedCoreObservationTower

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

@[simp] theorem empty_eventCount (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [IsEmpty P.Carrier]
    (g : P.Metric) (n : ℕ) : ((empty P g).history n).eventCount = 0 := rfl

private theorem empty_observe_eventCount (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [IsEmpty P.Carrier]
    (g : P.Metric) (b : ℝ) (hb : 0 ≤ b) :
    ((empty P g).toObservationTower.observe b hb).eventCount = 0 := by
  simp only [ObservationTower.observe, ObservationTower.atIndex]
  rw [EventData.ObservedHistory.restrict_eventCount]
  let t : Icc (0 : ℝ) ((empty P g).toObservationTower.history (Nat.ceil b)).horizon :=
    ⟨b, hb, by rw [ObservationTower.horizon_eq]; exact Nat.le_ceil b⟩
  have hlt := ((empty P g).toObservationTower.history (Nat.ceil b)).activeStage t |>.isLt
  have hzero : ((empty P g).toObservationTower.history (Nat.ceil b)).eventCount = 0 :=
    RetainedCoreObservationTower.empty_eventCount P g (Nat.ceil b)
  change (((empty P g).toObservationTower.history (Nat.ceil b)).activeStage t).val = 0
  omega

theorem towerExtinct_empty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [hP : IsEmpty P.Carrier]
    (g : P.Metric) :
    Extinction.Families.towerExtinct (empty P g).toObservationTower :=
  ⟨0, le_rfl, ⟨fun x => hP.false x⟩⟩

theorem exists_coreCompatible_extinct_tower_of_isEmpty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    [IsEmpty P.Carrier] (g : P.Metric) :
    ∃ T : RetainedCoreObservationTower P g,
      (∀ (b : ℝ) (hb : 0 ≤ b)
        (i : Fin (T.toObservationTower.observe b hb).eventCount),
        Nonempty
          (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion ((T.toObservationTower.observe b hb).event i).transition)) ∧
      hasCoreCompatibleEvents T.toObservationTower ∧
      (∀ (b : ℝ) (hb : 0 ≤ b)
        (i : Fin (T.toObservationTower.observe b hb).eventCount),
        ∀ q : ConnectedComponents ((T.toObservationTower.observe b hb).event i).discarded.Carrier,
          DifferentialGeometry.Topology.isPoincareStandard
            (((T.toObservationTower.observe b hb).event i).discarded.toClosedOrientedManifold
              |>.component q).Carrier) ∧
      Extinction.Families.towerExtinct T.toObservationTower := by
  refine ⟨empty P g, ?_, (empty P g).hasCoreCompatibleEvents_toObservationTower, ?_,
    towerExtinct_empty P g⟩
  · intro b hb i
    exact Fin.elim0 (Fin.cast (empty_observe_eventCount P g b hb) i)
  · intro b hb i
    exact Fin.elim0 (Fin.cast (empty_observe_eventCount P g b hb) i)

end RetainedCoreObservationTower

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology

theorem hasCoreCompatibleObservationTower_of_retainedCoreTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      Nonempty (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion ((T.toObservationTower.observe b hb).event i).transition))
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.toObservationTower.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.toObservationTower.observe b hb).event i).discarded.toClosedOrientedManifold
            |>.component q).Carrier)
    (hextinct : Extinction.Families.towerExtinct T.toObservationTower) :
    hasCoreCompatibleObservationTower M g :=
  ⟨T.toObservationTower, hc, T.hasCoreCompatibleEvents_toObservationTower, hctrl, hextinct⟩

theorem hasExtinctObservationTower_of_retainedCoreTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      Nonempty (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion ((T.toObservationTower.observe b hb).event i).transition))
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.toObservationTower.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.toObservationTower.observe b hb).event i).discarded.toClosedOrientedManifold
            |>.component q).Carrier)
    (hextinct : Extinction.Families.towerExtinct T.toObservationTower) :
    hasExtinctObservationTower M g :=
  hasExtinctObservationTower_of_coreCompatible M g
    (hasCoreCompatibleObservationTower_of_retainedCoreTower M g T hc hctrl hextinct)

theorem exists_poincare_controlled_extinction_of_retainedCoreTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      Nonempty (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion ((T.toObservationTower.observe b hb).event i).transition))
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b)
      (i : Fin (T.toObservationTower.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.toObservationTower.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.toObservationTower.observe b hb).event i).discarded.toClosedOrientedManifold
            |>.component q).Carrier)
    (hextinct : Extinction.Families.towerExtinct T.toObservationTower) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  exists_poincare_controlled_extinction_of_coreCompatible M g
    (hasCoreCompatibleObservationTower_of_retainedCoreTower M g T hc hctrl hextinct)

end DifferentialGeometry.RicciFlow.Surgery
