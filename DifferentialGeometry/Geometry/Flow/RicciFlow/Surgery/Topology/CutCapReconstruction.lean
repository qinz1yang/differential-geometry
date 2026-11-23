module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation
public import DifferentialGeometry.Topology.ThreeManifold.CutCapConnectedSumSmooth
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

section RetainedCoreExtinctHistorySource

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_poincare_controlled_extinction_of_retainedCoreHistory
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (H : RetainedCoreHistory.{u})
    (A : InitialIdentification
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H.toHistory)
    (hbfr : ∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing)
    (hctrl : ∀ i : Fin H.eventCount,
      (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  letI : Nonempty
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Carrier :=
    inferInstanceAs (Nonempty M.Carrier)
  exists_poincare_controlled_extinction_of_observedHistory
    (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H.toHistory A
    (fun i => (RetainedCoreEvent.toMetricCutCapEvent_hasCutCapCompletion (H.coreEvent i)
      (hbfr i)).some)
    (fun i =>
      RetainedCoreEvent.toMetricCutCapEvent_coreInclusionIsSmoothEmbedding (H.coreEvent i))
    (fun i => hctrl i)
    hempty

theorem RetainedCoreHistory.eventCount_pos_of_empty {P : OrientedThreeStage.{u}}
    {g : P.Metric} [Nonempty P.Carrier] (H : RetainedCoreHistory.{u})
    (A : InitialIdentification P g H.toHistory)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) : 0 < H.eventCount :=
  @ObservedHistory.eventCount_pos_of_empty H.toHistory A.initial_nonempty hempty

namespace ObservedHistory

theorem isEmpty_stage_last_of_restrict_last {H : ObservedHistory.{u}}
    (t : Icc (0 : ℝ) H.horizon)
    (h : IsEmpty ((H.restrict t).stage (Fin.last (H.restrict t).eventCount)).Carrier) :
    IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  have he : (H.restrict t).stage (Fin.last (H.restrict t).eventCount) =
      H.stage (H.activeStage t) := rfl
  rw [he] at h
  have hlast : H.activeStage t = Fin.last H.eventCount := H.empty_stage_is_last (H.activeStage t)
  rw [hlast] at h
  exact h

theorem exists_isEmpty_stage_iff_isEmpty_last_stage (H : ObservedHistory.{u}) :
    (∃ j : Fin (H.eventCount + 1), IsEmpty (H.stage j).Carrier) ↔
      IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  refine ⟨?_, fun h => ⟨Fin.last H.eventCount, h⟩⟩
  rintro ⟨j, hj⟩
  have hlast : j = Fin.last H.eventCount := ObservedHistory.empty_stage_is_last H j
  rw [hlast] at hj
  exact hj

end ObservedHistory

theorem MetricCutCapEvent.hasCutCapCompletion_of_boundaryFrameReversing
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
    (h : E.transition.boundaryFrameReversing) : E.hasCutCapCompletion :=
  ⟨E.transition.toSmoothCutCapCompletion h⟩

theorem RetainedCoreObservationTower.exists_retainedCoreHistory_extinct_of_towerExtinct
    {P : OrientedThreeStage.{u}} {g : P.Metric} (T : RetainedCoreObservationTower P g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    (hextinct : towerExtinct T.toObservationTower) :
    ∃ (H : RetainedCoreHistory.{u}) (_ : InitialIdentification P g H.toHistory),
      (∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin H.eventCount,
        (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  obtain ⟨b, hb, hempty⟩ := hextinct
  refine ⟨T.history (Nat.ceil b), T.initial (Nat.ceil b), ?_, ?_, ?_⟩
  · intro i
    exact hbfr (Nat.ceil b) i
  · intro i
    exact hctrl (Nat.ceil b) i
  · refine ObservedHistory.isEmpty_stage_last_of_restrict_last
      (H := (T.history (Nat.ceil b)).toHistory) ?_ ?_
    · refine ⟨b, hb, ?_⟩
      change b ≤ (T.history (Nat.ceil b)).horizon
      rw [T.horizon_eq]
      exact Nat.le_ceil b
    · simpa only [ObservationTower.observe, ObservationTower.atIndex,
        RetainedCoreObservationTower.toObservationTower] using hempty

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end RetainedCoreExtinctHistorySource

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.Topology
open scoped _root_.Manifold ContDiff
set_option autoImplicit false
universe u

structure CutCapSumData {M Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M Q) where
  Group : Type u
  finite_group : Finite Group
  assign : ConnectedComponents E.capped.Carrier → Group
  factors : Group → List (ConnectedComponents E.capped.Carrier)
  sphereProducts : Group → ℕ
  mem_factors : ∀ w K, K ∈ factors w ↔ assign K = w
  nodup_factors : ∀ w, (factors w).Nodup
  nonempty_factors : ∀ w, factors w ≠ []
  reconstruct : Diffeomorph (𝓡 3) (𝓡 3) M.Carrier
    (Σ w, (finiteConnectedSum ((factors w).map E.capped.component ++
      List.replicate (sphereProducts w) (sphereTwoTimesCircleLift.ulift.{0, u}))).Carrier) ∞

theorem cutCapSumData {M Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M Q) : Nonempty (CutCapSumData E) := by
  obtain ⟨W, hW, assign, L, k, hm, hn, hne, ⟨D⟩⟩ :=
    E.exists_diffeomorph_finiteConnectedSum_capComponents
  exact ⟨⟨W, hW, assign, L, k, hm, hn, hne, D⟩⟩

namespace CutCapSumData
variable {M Q : ClosedOrientedManifold.{u} 3} {E : SphericalCutCapTransition M Q}
  (R : CutCapSumData E)

theorem unique_component_assignment (K : ConnectedComponents E.capped.Carrier) :
    ∃! w, K ∈ R.factors w := by
  refine ⟨R.assign K, (R.mem_factors _ _).mpr rfl, ?_⟩
  intro w hw
  exact ((R.mem_factors w K).mp hw).symm

theorem disjoint_factor_lists {v w : R.Group} (h : v ≠ w) :
    List.Disjoint (R.factors v) (R.factors w) := by
  rw [List.disjoint_left]
  intro K hv hw
  exact h (((R.mem_factors v K).mp hv).symm.trans ((R.mem_factors w K).mp hw))

def componentEquiv : (Σ w : R.Group, {K // K ∈ R.factors w}) ≃
    ConnectedComponents E.capped.Carrier where
  toFun x := x.2.1
  invFun K := ⟨R.assign K, K, (R.mem_factors _ _).mpr rfl⟩
  left_inv x := by
    rcases x with ⟨w, K, hK⟩
    have h := (R.mem_factors w K).mp hK
    cases h
    rfl
  right_inv _ := rfl

end CutCapSumData

open DifferentialGeometry.RicciFlow.Surgery.Topology

theorem smooth_event_reconstruction {P Q D N : OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X) :
    Nonempty (CutCapSumData
      (DifferentialGeometry.RicciFlow.Surgery.Topology.SphericalCutCapTransition.ofSmoothCutCapTransition X h)) :=
  cutCapSumData _

theorem smooth_event_maps_are {P Q D N : OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X) :
    let E := DifferentialGeometry.RicciFlow.Surgery.Topology.SphericalCutCapTransition.ofSmoothCutCapTransition X h
    (E.presentation : N.Carrier → Q.Carrier ⊕ D.Carrier) = X.presentation ∧
      ∀ x : X.trace.tubes.core, E.capping.coreInclusion x = X.trace.capping.coreInclusion x :=
  ⟨rfl, h.coreInclusion_eq⟩

theorem observation_event_reconstructions {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (hbfr : T.hasBoundaryFrameReversing)
    (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.toObservationTower.observe b hb).eventCount) :
    ∃ h : SmoothCutCapCompletion ((T.toObservationTower.observe b hb).event i).transition,
      Nonempty (CutCapSumData
        (DifferentialGeometry.RicciFlow.Surgery.Topology.SphericalCutCapTransition.ofSmoothCutCapTransition
          ((T.toObservationTower.observe b hb).event i).transition h)) := by
  obtain ⟨h⟩ := T.hasCutCapCompletion_toObservationTower hbfr b hb i
  exact ⟨h, smooth_event_reconstruction _ h⟩

end DifferentialGeometry.RicciFlow.Surgery
