module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.TowerExtinctionBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionBound
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section


open DifferentialGeometry.Analysis.ODE

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology (ClosedOrientedManifold)

def HasControlledExtinctionWithin (M : ClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) (B : ℝ) : Prop :=
  ∃ W : PoincareControlledExtinction M g, W.time ≤ B

theorem nonempty_poincareControlledExtinction_of_hasControlledExtinctionWithin
    {M : ClosedOrientedManifold.{u} 3}
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier} {B : ℝ}
    (h : HasControlledExtinctionWithin M g B) :
    Nonempty (PoincareControlledExtinction M g) :=
  h.elim fun W _ => ⟨W⟩

theorem not_hasControlledExtinctionWithin_of_nonpos
    {M : ClosedOrientedManifold.{u} 3}
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier} {B : ℝ} (hB : B ≤ 0) :
    ¬ HasControlledExtinctionWithin M g B := by
  rintro ⟨W, hW⟩
  linarith [W.time_pos, hW, hB]

theorem hasControlledExtinctionWithin_of_observedHistory
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (H : EventData.ObservedHistory.{u})
    (A : InitialIdentification P g H) [Nonempty P.Carrier]
    (hc : (i : Fin H.eventCount) → DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition)
    (hout : (i : Fin H.eventCount) →
      letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : (H.event i).old => (H.event i).transition.trace.capping.coreInclusion x.1))
    (hctrl : ∀ i : Fin H.eventCount, ∀ c : ConnectedComponents (H.event i).discarded.Carrier,
      DifferentialGeometry.Topology.isPoincareStandard
        ((H.event i).discarded.toClosedOrientedManifold.component c).Carrier)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier)
    {B : ℝ} (hB : H.time (Fin.last H.eventCount) ≤ B) :
    HasControlledExtinctionWithin P.toClosedOrientedManifold g B := by
  have hn : 0 < H.eventCount :=
    @EventData.ObservedHistory.eventCount_pos_of_empty H A.initial_nonempty hempty
  refine ⟨{ history := H.toSurgeryFiniteSurgeryHistoryOfCutCapCompletion hn hc hout
            time := H.time (Fin.last H.eventCount)
            time_pos := H.last_time_pos hn
            initial := A.toFiniteSurgeryHistory hn (H.toSurgeryEvents hc hout)
              (H.toSurgeryEvents_initial hc hout) (H.toSurgeryEvents_output hc hout)
            controlled := ?_
            extinct := ?_ }, hB⟩
  · intro i
    exact DifferentialGeometry.Topology.ThreeManifold.Surgery.ofSmoothCutCapTransition_poincareControlled
      (H.event i).transition (hc i) (hctrl i)
  · exact ⟨rfl, hempty⟩

theorem hasControlledExtinctionWithin_of_tower_extinctBy
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)
    [Nonempty P.Carrier]
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion ((T.observe b hb).event i).transition)
    (hout : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      letI : ChartedSpace (EuclideanHalfSpace 3) ((T.observe b hb).event i).old :=
        ((T.observe b hb).event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : ((T.observe b hb).event i).old =>
          ((T.observe b hb).event i).transition.trace.capping.coreInclusion x.1))
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.observe b hb).event i).discarded.toClosedOrientedManifold.component q).Carrier)
    {B : ℝ} (h : T.ExtinctBy B) :
    HasControlledExtinctionWithin P.toClosedOrientedManifold g B := by
  obtain ⟨b, hb, hbB, hempty⟩ := h
  refine hasControlledExtinctionWithin_of_observedHistory P g (T.observe b hb.le)
    (T.observeInitial b hb.le) (hc b hb.le) (hout b hb.le) (hctrl b hb.le) hempty ?_
  calc (T.observe b hb.le).time (Fin.last (T.observe b hb.le).eventCount)
      ≤ (T.observe b hb.le).horizon := EventData.ObservedHistory.time_le_horizon_at _ _
    _ = b := T.observe_horizon b hb.le
    _ ≤ B := hbB

theorem hasControlledExtinctionWithin_of_tower_extinctAbove
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)
    [Nonempty P.Carrier]
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion ((T.observe b hb).event i).transition)
    (hout : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      letI : ChartedSpace (EuclideanHalfSpace 3) ((T.observe b hb).event i).old :=
        ((T.observe b hb).event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : ((T.observe b hb).event i).old =>
          ((T.observe b hb).event i).transition.trace.capping.coreInclusion x.1))
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.observe b hb).event i).discarded.toClosedOrientedManifold.component q).Carrier)
    {B : ℝ} (h : T.ExtinctAbove B) :
    HasControlledExtinctionWithin P.toClosedOrientedManifold g (max 1 (B + 1)) :=
  hasControlledExtinctionWithin_of_tower_extinctBy T hc hout hctrl
    (T.extinctBy_of_extinctAbove h)

theorem hasControlledExtinctionWithin_of_tower_uniformRecordsAbove
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)
    [Nonempty P.Carrier]
    (hc : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion ((T.observe b hb).event i).transition)
    (hout : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      letI : ChartedSpace (EuclideanHalfSpace 3) ((T.observe b hb).event i).old :=
        ((T.observe b hb).event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : ((T.observe b hb).event i).old =>
          ((T.observe b hb).event i).transition.trace.capping.coreInclusion x.1))
    (hctrl : ∀ (b : ℝ) (hb : 0 ≤ b) (i : Fin (T.observe b hb).eventCount),
      ∀ q : ConnectedComponents ((T.observe b hb).event i).discarded.Carrier,
        DifferentialGeometry.Topology.isPoincareStandard
          (((T.observe b hb).event i).discarded.toClosedOrientedManifold.component q).Carrier)
    {c A : ℝ} (h : T.UniformRecordsAbove c A) :
    HasControlledExtinctionWithin P.toClosedOrientedManifold g
      (max 1 (extinctionThreshold c A + 1)) :=
  hasControlledExtinctionWithin_of_tower_extinctBy T hc hout hctrl
    (T.extinctBy_extinctionThreshold_of_uniformRecordsAbove h)

theorem exists_poincare_controlled_extinction_of_retainedCoreTower_timeLe
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {B : ℝ} (hB : T.toObservationTower.ExtinctBy B) :
    HasControlledExtinctionWithin M.toClosedOrientedManifold g B :=
  letI : Nonempty (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold
      M.toClosedOrientedManifold).Carrier := M.connected.toNonempty
  hasControlledExtinctionWithin_of_tower_extinctBy T.toObservationTower
    (fun b hb i => (T.hasCutCapCompletion_toObservationTower hbfr b hb i).some)
    (fun b hb i => T.coreInclusionIsSmoothEmbedding_toObservationTower b hb i)
    (fun b hb i q => T.poincareStandardDiscarded_toObservationTower hctrl b hb i q)
    hB

theorem exists_poincare_controlled_extinction_of_retainedCoreTower_uniformRecordsAbove_timeLe
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {c A : ℝ} (h : T.toObservationTower.UniformRecordsAbove c A) :
    HasControlledExtinctionWithin M.toClosedOrientedManifold g
      (max 1 (extinctionThreshold c A + 1)) :=
  letI : Nonempty (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold
      M.toClosedOrientedManifold).Carrier := M.connected.toNonempty
  hasControlledExtinctionWithin_of_tower_uniformRecordsAbove T.toObservationTower
    (fun b hb i => (T.hasCutCapCompletion_toObservationTower hbfr b hb i).some)
    (fun b hb i => T.coreInclusionIsSmoothEmbedding_toObservationTower b hb i)
    (fun b hb i q => T.poincareStandardDiscarded_toObservationTower hctrl b hb i q)
    h

end DifferentialGeometry.RicciFlow.Surgery

end


open DifferentialGeometry.Analysis.ODE

set_option autoImplicit false

noncomputable section

open Set

open scoped Topology Manifold

namespace DifferentialGeometry.RicciFlow.Surgery.Topology


universe u

namespace ObservationTower

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem not_extinctBy_of_nonpos (T : ObservationTower P g) {B : ℝ} (hB : B ≤ 0) :
    ¬ T.ExtinctBy B := by
  rintro ⟨b, hb, hbB, _⟩
  exact (not_lt.mpr (hbB.trans hB)) hb

theorem extinctBy_of_extinctAbove_lt (T : ObservationTower P g) {B B' : ℝ}
    (hBB' : max 0 B < B') (h : T.ExtinctAbove B) : T.ExtinctBy B' :=
  ⟨B', lt_of_le_of_lt (le_max_left 0 B) hBB', le_rfl,
    h B' (lt_of_le_of_lt (le_max_left 0 B) hBB')
      (lt_of_le_of_lt (le_max_right 0 B) hBB')⟩

theorem extinctAbove_iff_forall_extinctBy (T : ObservationTower P g) {B : ℝ} :
    T.ExtinctAbove B ↔ ∀ B' : ℝ, max 0 B < B' → T.ExtinctBy B' := by
  constructor
  · intro h B' hB'
    exact T.extinctBy_of_extinctAbove_lt hB' h
  · intro h b hb hBb
    have hmax : max 0 B < b := max_lt hb hBb
    have hlo : max 0 B < (max 0 B + b) / 2 := by linarith
    have hhi : (max 0 B + b) / 2 < b := by linarith
    obtain ⟨b₀, hb₀, hb₀le, hempty⟩ := h ((max 0 B + b) / 2) hlo
    have hb₀b : b₀ ≤ b := hb₀le.trans hhi.le
    exact @ObservationTower.empty_absorbing P g T b₀ b hb₀.le hb.le hb₀b hempty

theorem uniformRecordsAbove_iff_forall_extinctBy (T : ObservationTower P g) {c A : ℝ} :
    T.UniformRecordsAbove c A ↔
      ∀ B' : ℝ, max 0 (extinctionThreshold c A) < B' → T.ExtinctBy B' :=
  (T.extinctAbove_extinctionThreshold_iff_uniformRecordsAbove.symm).trans
    (T.extinctAbove_iff_forall_extinctBy (B := extinctionThreshold c A))

theorem uniformScalarComparisonsAbove_iff_extinctAbove (T : ObservationTower P g) {c A : ℝ} :
    T.UniformScalarComparisonsAbove c A ↔ T.ExtinctAbove (extinctionThreshold c A) :=
  (T.uniformRecordsAbove_iff_uniformScalarComparisonsAbove.symm).trans
    (T.extinctAbove_extinctionThreshold_iff_uniformRecordsAbove (c := c)).symm

theorem uniformSlopeBoundsAbove_iff_extinctAbove (T : ObservationTower P g) {c A : ℝ}
    (hc : 0 < c) :
    T.UniformSlopeBoundsAbove c A ↔ T.ExtinctAbove (extinctionThreshold c A) :=
  ⟨fun h => T.extinctAbove_extinctionThreshold_of_uniformRecordsAbove
      (T.uniformRecordsAbove_of_uniformSlopeBoundsAbove hc h),
    fun h b hb hlt terminal =>
      False.elim ((ConnectedComponents.isEmpty_iff_isEmpty.mpr (h b hb hlt)).false terminal)⟩

theorem not_extinctBy_extinctionThreshold_of_nonpos (T : ObservationTower P g) {c A : ℝ}
    (h : extinctionThreshold c A ≤ 0) : ¬ T.ExtinctBy (extinctionThreshold c A) :=
  T.not_extinctBy_of_nonpos h

theorem not_extinctBy_extinctionThreshold_zero (T : ObservationTower P g) {c : ℝ} (hc : 0 < c) :
    ¬ T.ExtinctBy (extinctionThreshold c 0) :=
  T.not_extinctBy_extinctionThreshold_of_nonpos (by
    rw [(extinctionThreshold_eq_zero_iff hc le_rfl).mpr rfl])

theorem time_last_le_extinctionThreshold_of_uniformRecordsAbove (T : ObservationTower P g)
    {c A b : ℝ} (hB0 : 0 ≤ extinctionThreshold c A) (hrec : T.UniformRecordsAbove c A)
    (hb : 0 < b) :
    (T.observe b hb.le).time (Fin.last (T.observe b hb.le).eventCount) ≤
      extinctionThreshold c A := by
  have habove : T.ExtinctAbove (extinctionThreshold c A) :=
    T.extinctAbove_extinctionThreshold_of_uniformRecordsAbove hrec
  refine EventData.ObservedHistory.time_last_le_of_nonemptySliceBounded (T.observe b hb.le) hB0 ?_
  intro t hne
  have hsub : t = (⟨t.1, t.2.1, t.2.2⟩ : Icc (0 : ℝ) (T.observe b hb.le).horizon) :=
    Subtype.ext rfl
  rw [hsub] at hne
  by_contra hnot
  have ht : extinctionThreshold c A < t.1 := lt_of_not_ge hnot
  have ht0 : 0 < t.1 := lt_of_le_of_lt hB0 ht
  have hstage := T.observe_slice_stage t.1 b ht0.le hb.le t.2.2 ⟨t.1, t.2.1, le_rfl⟩
  have haccess : (T.observe t.1 ht0.le).activeStage ⟨t.1, t.2.1, le_rfl⟩ =
      Fin.last (T.observe t.1 ht0.le).eventCount :=
    EventData.ObservedHistory.activeStage_at_horizon (T.observe t.1 ht0.le)
  have hslice : IsEmpty ((T.observe t.1 ht0.le).stageAt ⟨t.1, t.2.1, le_rfl⟩).Carrier := by
    change IsEmpty ((T.observe t.1 ht0.le).stage
      ((T.observe t.1 ht0.le).activeStage ⟨t.1, t.2.1, le_rfl⟩)).Carrier
    rw [haccess]
    exact habove t.1 ht0 ht
  exact (not_nonempty_iff.mpr (hstage ▸ hslice)) hne

theorem extinctBy_extinctionThreshold_of_uniformRecordsAbove_of_nonempty
    (T : ObservationTower P g) [Nonempty P.Carrier] {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hrec : T.UniformRecordsAbove c A) :
    T.ExtinctBy (extinctionThreshold c A) := by
  have hB0 : 0 ≤ extinctionThreshold c A := extinctionThreshold_nonneg hc hA
  have habove : T.ExtinctAbove (extinctionThreshold c A) :=
    T.extinctAbove_extinctionThreshold_of_uniformRecordsAbove hrec
  have hb : 0 < max 1 (extinctionThreshold c A + 1) :=
    lt_of_lt_of_le one_pos (le_max_left 1 (extinctionThreshold c A + 1))
  have hlt : extinctionThreshold c A < max 1 (extinctionThreshold c A + 1) :=
    lt_of_lt_of_le (lt_add_one (extinctionThreshold c A))
      (le_max_right 1 (extinctionThreshold c A + 1))
  let H := T.observe (max 1 (extinctionThreshold c A + 1)) hb.le
  have hemptyH : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier :=
    habove (max 1 (extinctionThreshold c A + 1)) hb hlt
  have hstage0 : Nonempty (H.stage 0).Carrier :=
    (T.observeInitial (max 1 (extinctionThreshold c A + 1)) hb.le).initial_nonempty
  have hn : 0 < H.eventCount := @EventData.ObservedHistory.eventCount_pos_of_empty H hstage0 hemptyH
  have hbnd : H.time (Fin.last H.eventCount) ≤ extinctionThreshold c A :=
    T.time_last_le_extinctionThreshold_of_uniformRecordsAbove hB0 hrec hb
  have hTb : H.time (Fin.last H.eventCount) ≤ max 1 (extinctionThreshold c A + 1) :=
    H.time_le_horizon_at (Fin.last H.eventCount)
  have hIsExt : EventData.ObservedHistory.IsExtinctAtHorizon
      (H.restrict ⟨H.time (Fin.last H.eventCount), H.time_nonneg _, hTb⟩) := by
    change IsEmpty ((H.restrict ⟨H.time (Fin.last H.eventCount), H.time_nonneg _, hTb⟩).stage
      (Fin.last (H.restrict ⟨H.time (Fin.last H.eventCount), H.time_nonneg _,
        hTb⟩).eventCount)).Carrier
    rw [← EventData.ObservedHistory.activeStage_at_horizon
      (H.restrict ⟨H.time (Fin.last H.eventCount), H.time_nonneg _, hTb⟩)]
    change IsEmpty ((H.restrict ⟨H.time (Fin.last H.eventCount), H.time_nonneg _, hTb⟩).stageAt
      ⟨H.time (Fin.last H.eventCount), H.time_nonneg _, le_rfl⟩).Carrier
    rw [EventData.ObservedHistory.restrict_stageAt H
      ⟨H.time (Fin.last H.eventCount), H.time_nonneg _, hTb⟩
      ⟨H.time (Fin.last H.eventCount), H.time_nonneg _,
        le_rfl⟩]
    rw [show H.stageAt ⟨H.time (Fin.last H.eventCount), H.time_nonneg _, hTb⟩ =
      H.stage (Fin.last H.eventCount) from
      congrArg H.stage (H.activeStage_at_time (Fin.last H.eventCount))]
    exact hemptyH
  exact ⟨H.time (Fin.last H.eventCount), H.last_time_pos hn, hbnd,
    (EventData.ObservedHistory.isExtinctAtHorizon_iff_of_samePresentation
      (T.observe_restrict (H.time (Fin.last H.eventCount)) (max 1 (extinctionThreshold c A + 1))
        (H.time_nonneg _) hb.le hTb)).mp hIsExt⟩

theorem uniformRecordsAbove_iff_extinctBy_extinctionThreshold (T : ObservationTower P g)
    [Nonempty P.Carrier] {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    T.UniformRecordsAbove c A ↔ T.ExtinctBy (extinctionThreshold c A) :=
  ⟨fun h => T.extinctBy_extinctionThreshold_of_uniformRecordsAbove_of_nonempty hc hA h,
    fun h => T.uniformRecordsAbove_of_extinctAbove_extinctionThreshold
      (T.extinctAbove_of_extinctBy h)⟩

def RecordsAtEveryPositiveHorizon (T : ObservationTower P g) (c A : ℝ) : Prop :=
  ∀ (b : ℝ) (hb : 0 < b),
    ∀ _terminal : ConnectedComponents ((T.observe b hb.le).stage
      (Fin.last (T.observe b hb.le).eventCount)).Carrier,
      Nonempty (Extinction.Families.ObservedComparisonRecord (T.observe b hb.le) c A)

theorem uniformRecordsAbove_of_recordsAtEveryPositiveHorizon (T : ObservationTower P g)
    {c A : ℝ} (h : T.RecordsAtEveryPositiveHorizon c A) : T.UniformRecordsAbove c A :=
  fun b hb _hlt terminal => h b hb terminal

theorem extinctAbove_extinctionThreshold_of_recordsAtEveryPositiveHorizon
    (T : ObservationTower P g) {c A : ℝ} (h : T.RecordsAtEveryPositiveHorizon c A) :
    T.ExtinctAbove (extinctionThreshold c A) :=
  T.uniformRecordsAbove_iff_isEmpty_above_threshold.mp
    (T.uniformRecordsAbove_of_recordsAtEveryPositiveHorizon h)

theorem recordsAtEveryPositiveHorizon_iff_records_below_threshold_and_extinctAbove
    (T : ObservationTower P g) {c A : ℝ} :
    T.RecordsAtEveryPositiveHorizon c A ↔
      ((∀ (b : ℝ) (hb : 0 < b), b ≤ extinctionThreshold c A →
        ∀ _terminal : ConnectedComponents ((T.observe b hb.le).stage
          (Fin.last (T.observe b hb.le).eventCount)).Carrier,
          Nonempty (Extinction.Families.ObservedComparisonRecord (T.observe b hb.le) c A)) ∧
       T.ExtinctAbove (extinctionThreshold c A)) := by
  constructor
  · intro h
    exact ⟨fun b hb _hle terminal => h b hb terminal,
      T.extinctAbove_extinctionThreshold_of_recordsAtEveryPositiveHorizon h⟩
  · rintro ⟨hbelow, habove⟩ b hb terminal
    by_cases hle : b ≤ extinctionThreshold c A
    · exact hbelow b hb hle terminal
    · exact False.elim ((ConnectedComponents.isEmpty_iff_isEmpty.mpr
        (habove b hb (lt_of_not_ge hle))).false terminal)

theorem bound_nonneg_of_recordsAtEveryPositiveHorizon (T : ObservationTower P g) {c A : ℝ}
    (h : T.RecordsAtEveryPositiveHorizon c A) {b : ℝ} (hb : 0 < b)
    (hne : Nonempty ((T.observe b hb.le).stage
      (Fin.last (T.observe b hb.le).eventCount)).Carrier) :
    0 ≤ A :=
  (h b hb (ConnectedComponents.mk hne.some)).some.bound_nonneg

theorem recordsAtEveryPositiveHorizon_empty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [hP : IsEmpty P.Carrier]
    (g : P.Metric) (c A : ℝ) :
    (RetainedCoreObservationTower.empty P g).toObservationTower.RecordsAtEveryPositiveHorizon
      c A := by
  intro b hb terminal
  have h0 : IsEmpty (((RetainedCoreObservationTower.empty P g).toObservationTower.observe 0
      le_rfl).stage
      (Fin.last ((RetainedCoreObservationTower.empty P g).toObservationTower.observe 0
        le_rfl).eventCount)).Carrier :=
    ⟨fun x => hP.false x⟩
  exact False.elim ((ConnectedComponents.isEmpty_iff_isEmpty.mpr
    (@ObservationTower.empty_absorbing P g
      ((RetainedCoreObservationTower.empty P g).toObservationTower) 0 b le_rfl hb.le hb.le
        h0)).false terminal)

end ObservationTower

theorem exists_poincare_controlled_extinction_of_retainedCoreTower_extinctAbove_lt
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {B B' : ℝ} (hBB' : max 0 B < B') (h : T.toObservationTower.ExtinctAbove B) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  Extinction.Families.exists_poincare_controlled_extinction_of_retainedCoreTower_extinctBy M g T hbfr hctrl
    (T.toObservationTower.extinctBy_of_extinctAbove_lt hBB' h)

end DifferentialGeometry.RicciFlow.Surgery.Topology
