module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ControlledExtinctionTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.OpenCoreSubmanifold
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

def hasCoreCompatibleEventsOfHistory (H : EventData.ObservedHistory.{u}) : Prop :=
  ∀ i : Fin H.eventCount, (H.event i).coreCompatibility

def hasCoreCompatibleEvents {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) : Prop :=
  ∀ (b : ℝ) (hb : 0 ≤ b), hasCoreCompatibleEventsOfHistory (T.observe b hb)

def hasCoreCompatibleObservationTower
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) : Prop :=
  ∃ T : ObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g,
    (∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      Nonempty (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion ((T.observe b hb).event i).transition)) ∧
    hasCoreCompatibleEvents T ∧
    (∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.observe b hb).event i).discarded.toClosedOrientedManifold.component q).Carrier) ∧
    Extinction.Families.towerExtinct T

theorem hasExtinctObservationTower_of_coreCompatible
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : hasCoreCompatibleObservationTower M g) : hasExtinctObservationTower M g := by
  obtain ⟨T, hc, hcore, hctrl, hextinct⟩ := h
  exact ⟨T, hc, fun b hb i =>
    ((T.observe b hb).event i).coreInclusion_isSmoothEmbedding_of_coreCompatibility (hcore b hb i),
    hctrl, hextinct⟩

theorem exists_poincare_controlled_extinction_of_coreCompatible
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : hasCoreCompatibleObservationTower M g) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  exists_poincare_controlled_extinction_of_extinctObservationTower M g
    (hasExtinctObservationTower_of_coreCompatible M g h)

theorem exists_isOpenCoreSubmanifold {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) :
    ∃ (old : Type u) (oldTop : TopologicalSpace old)
      (oldCharts : ChartedSpace (EuclideanHalfSpace 3) old) (ι : old → X.trace.tubes.core),
      @IsOpenCoreSubmanifold P Q D N X old oldTop oldCharts ι :=
  ⟨↥(⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩ :
      TopologicalSpace.Opens X.trace.tubes.core),
    inferInstance, X.coreOpensCharts _, Subtype.val,
    X.isOpenCoreSubmanifold_retainedCore⟩

end DifferentialGeometry.RicciFlow.Surgery
