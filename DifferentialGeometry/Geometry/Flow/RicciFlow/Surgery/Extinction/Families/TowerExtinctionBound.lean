module

public import DifferentialGeometry.Analysis.ODE.ScalarThreshold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreUniformRecords
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Order.Notation

@[expose] public section


open DifferentialGeometry.Analysis.ODE

set_option autoImplicit false

noncomputable section

open scoped Manifold

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology


universe u

namespace ObservationTower
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

def _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.ExtinctBy (T : Surgery.Topology.ObservationTower P g) (B : ℝ) : Prop :=
  ∃ (b : ℝ) (hb : 0 < b), b ≤ B ∧
    IsEmpty ((T.observe b hb.le).stage
      (Fin.last (T.observe b hb.le).eventCount)).Carrier

def _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.ExtinctAbove (T : Surgery.Topology.ObservationTower P g) (B : ℝ) : Prop :=
  ∀ (b : ℝ) (hb : 0 < b), B < b →
    IsEmpty ((T.observe b hb.le).stage
      (Fin.last (T.observe b hb.le).eventCount)).Carrier

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctBy_mono (T : Surgery.Topology.ObservationTower P g) {B B' : ℝ} (hBB' : B ≤ B')
    (h : T.ExtinctBy B) : T.ExtinctBy B' := by
  obtain ⟨b, hb, hbB, hempty⟩ := h
  exact ⟨b, hb, hbB.trans hBB', hempty⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctAbove_of_extinctBy (T : Surgery.Topology.ObservationTower P g) {B : ℝ}
    (h : T.ExtinctBy B) : T.ExtinctAbove B := by
  obtain ⟨b, hb, hbB, hempty⟩ := h
  intro b' hb' hBb'
  exact @Surgery.Topology.ObservationTower.empty_absorbing P g T b b' hb.le hb'.le (hbB.trans hBb'.le) hempty

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctAbove_mono (T : Surgery.Topology.ObservationTower P g) {B B' : ℝ} (hBB' : B ≤ B')
    (h : T.ExtinctAbove B) : T.ExtinctAbove B' :=
  fun b hb hlt => h b hb (hBB'.trans_lt hlt)

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.towerExtinct_of_extinctBy (T : Surgery.Topology.ObservationTower P g) {B : ℝ}
    (h : T.ExtinctBy B) : towerExtinct T := by
  obtain ⟨b, hb, _hbB, hempty⟩ := h
  exact ⟨b, hb.le, hempty⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.towerExtinct_of_extinctAbove (T : Surgery.Topology.ObservationTower P g) {B : ℝ}
    (h : T.ExtinctAbove B) : towerExtinct T := by
  let b := max 1 (B + 1)
  have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_left 1 (B + 1))
  exact ⟨b, hb.le, h b hb (lt_of_lt_of_le (lt_add_one B) (le_max_right 1 (B + 1)))⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctBy_of_extinctAbove (T : Surgery.Topology.ObservationTower P g) {B : ℝ}
    (h : T.ExtinctAbove B) : T.ExtinctBy (max 1 (B + 1)) := by
  let b := max 1 (B + 1)
  have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_left 1 (B + 1))
  exact ⟨b, hb, le_rfl,
    h b hb (lt_of_lt_of_le (lt_add_one B) (le_max_right 1 (B + 1)))⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.exists_extinctBy_iff_towerExtinct (T : Surgery.Topology.ObservationTower P g) :
    (∃ B : ℝ, T.ExtinctBy B) ↔ towerExtinct T := by
  constructor
  · rintro ⟨B, hB⟩
    exact T.towerExtinct_of_extinctBy hB
  · intro h
    obtain ⟨B, hB, hbnd⟩ := (Surgery.Topology.ObservationTower.towerExtinct_iff_exists_eventually_extinct T).mp h
    exact ⟨B, ⟨B, hB, le_rfl, hbnd B hB.le le_rfl⟩⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctAbove_iff_towerExtinct (T : Surgery.Topology.ObservationTower P g) :
    (∃ B : ℝ, T.ExtinctAbove B) ↔ towerExtinct T := by
  constructor
  · rintro ⟨B, hB⟩
    exact T.towerExtinct_of_extinctAbove hB
  · intro h
    obtain ⟨B, hB, hbnd⟩ := (Surgery.Topology.ObservationTower.towerExtinct_iff_exists_eventually_extinct T).mp h
    exact ⟨B, fun b hbb hBb => hbnd b hbb.le hBb.le⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctAbove_extinctionThreshold_of_uniformRecordsAbove (T : Surgery.Topology.ObservationTower P g)
    {c A : ℝ} (h : T.UniformRecordsAbove c A) :
    T.ExtinctAbove (extinctionThreshold c A) :=
  T.uniformRecordsAbove_iff_isEmpty_above_threshold.mp h

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctBy_extinctionThreshold_of_uniformRecordsAbove (T : Surgery.Topology.ObservationTower P g)
    {c A : ℝ} (h : T.UniformRecordsAbove c A) :
    T.ExtinctBy (max 1 (extinctionThreshold c A + 1)) :=
  T.extinctBy_of_extinctAbove (T.extinctAbove_extinctionThreshold_of_uniformRecordsAbove h)

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.uniformRecordsAbove_of_extinctAbove_extinctionThreshold (T : Surgery.Topology.ObservationTower P g)
    {c A : ℝ} (h : T.ExtinctAbove (extinctionThreshold c A)) :
    T.UniformRecordsAbove c A :=
  T.uniformRecordsAbove_iff_isEmpty_above_threshold.mpr h

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctAbove_extinctionThreshold_iff_uniformRecordsAbove (T : Surgery.Topology.ObservationTower P g)
    {c A : ℝ} :
    T.ExtinctAbove (extinctionThreshold c A) ↔ T.UniformRecordsAbove c A :=
  T.uniformRecordsAbove_iff_isEmpty_above_threshold.symm

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.uniformRecordsAbove_mono (T : Surgery.Topology.ObservationTower P g) {c A A' : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hAA' : A ≤ A') (h : T.UniformRecordsAbove c A) :
    T.UniformRecordsAbove c A' := by
  intro b hb hlt terminal
  have hle : extinctionThreshold c A ≤ extinctionThreshold c A' :=
    (extinctionThreshold_strictMonoOn hc).monotoneOn hA (hA.trans hAA') hAA'
  obtain ⟨R⟩ := h b hb (hle.trans_lt hlt) terminal
  refine ⟨?_⟩
  exact { value := R.value, hypotheses := R.hypotheses, initial_le := R.initial_le.trans hAA' }

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctAbove_empty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [hP : IsEmpty P.Carrier]
    (g : P.Metric) (B : ℝ) :
    (Surgery.Topology.RetainedCoreObservationTower.empty P g).toObservationTower.ExtinctAbove B := by
  intro b hb _
  change IsEmpty P.Carrier
  exact hP

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctBy_empty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [hP : IsEmpty P.Carrier]
    (g : P.Metric) {B : ℝ} (hB : 0 < B) :
    (Surgery.Topology.RetainedCoreObservationTower.empty P g).toObservationTower.ExtinctBy B := by
  refine ⟨B, hB, le_rfl, ?_⟩
  change IsEmpty P.Carrier
  exact hP

end ObservationTower

theorem exists_poincare_controlled_extinction_of_retainedCoreTower_extinctBy
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : Surgery.Topology.RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {B : ℝ} (hB : T.toObservationTower.ExtinctBy B) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  exists_poincare_controlled_extinction_of_retainedCoreTower_cutCap M g T hbfr hctrl
    (T.toObservationTower.towerExtinct_of_extinctBy hB)

theorem exists_poincare_controlled_extinction_of_retainedCoreTower_extinctAbove
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : Surgery.Topology.RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    {B : ℝ} (hB : T.toObservationTower.ExtinctAbove B) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  exists_poincare_controlled_extinction_of_retainedCoreTower_extinctBy M g T hbfr hctrl
    (T.toObservationTower.extinctBy_of_extinctAbove hB)

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Families

end

section RetainedCoreExtinctionLevelMerge

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Analysis.ODE

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_restrict_isExtinctAtHorizon_of_isExtinctAtHorizon (H : EventData.ObservedHistory.{u})
    (h : H.IsExtinctAtHorizon) :
    ∃ t : Icc (0 : ℝ) H.horizon, (H.restrict t).IsExtinctAtHorizon := by
  refine ⟨⟨H.horizon, H.horizon_nonneg, le_rfl⟩, ?_⟩
  rw [EventData.ObservedHistory.IsExtinctAtHorizon] at h ⊢
  have hstage : (H.restrict ⟨H.horizon, H.horizon_nonneg, le_rfl⟩).stage
      (Fin.last (H.restrict ⟨H.horizon, H.horizon_nonneg, le_rfl⟩).eventCount) =
      H.stage (Fin.last H.eventCount) := by
    rw [← H.activeStage_at_horizon]
    rfl
  rwa [hstage]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.not_restrict_zero_isExtinctAtHorizon {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (H : EventData.ObservedHistory.{u}) (A : Surgery.Topology.InitialIdentification P g H) [Nonempty P.Carrier] :
    ¬ (H.restrict ⟨0, le_rfl, H.horizon_nonneg⟩).IsExtinctAtHorizon := by
  intro h
  have hzero : H.activeStage ⟨0, le_rfl, H.horizon_nonneg⟩ = 0 := by
    have h0 := H.activeStage_at_time (0 : Fin (H.eventCount + 1))
    simpa [H.time_zero] using h0
  have hcount : (H.restrict ⟨0, le_rfl, H.horizon_nonneg⟩).eventCount = 0 := by
    rw [EventData.ObservedHistory.restrict_eventCount]
    exact congrArg Fin.val hzero
  have hlast : Fin.last (H.restrict ⟨0, le_rfl, H.horizon_nonneg⟩).eventCount =
      (0 : Fin ((H.restrict ⟨0, le_rfl, H.horizon_nonneg⟩).eventCount + 1)) :=
    Fin.ext (by simpa using hcount)
  rw [EventData.ObservedHistory.IsExtinctAtHorizon, hlast] at h
  have hne : Nonempty ((H.restrict ⟨0, le_rfl, H.horizon_nonneg⟩).stage 0).Carrier := by
    rw [EventData.ObservedHistory.restrict_stage_zero]
    exact A.initial_nonempty
  exact hne.elim h.false

end ObservedHistory

namespace ObservationTower
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.exists_uniformRecordsAbove_of_towerExtinct {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : Surgery.Topology.ObservationTower P g) (h : towerExtinct T) :
    ∃ c A : ℝ, T.UniformRecordsAbove c A := by
  obtain ⟨B, hB⟩ := T.extinctAbove_iff_towerExtinct.mpr h
  obtain ⟨c, A, -, -, hBA⟩ := exists_extinctionThreshold_ge B
  exact ⟨c, A, T.uniformRecordsAbove_of_extinctAbove_extinctionThreshold
    (T.extinctAbove_mono hBA hB)⟩

end ObservationTower

namespace RetainedCoreObservationTower
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreObservationTower.not_history_zero_isExtinctAtHorizon (T : Surgery.Topology.RetainedCoreObservationTower P g)
    [Nonempty P.Carrier] : ¬ (T.history 0).toHistory.IsExtinctAtHorizon := by
  intro h
  have hcount : (T.history 0).toHistory.eventCount = 0 :=
    EventData.ObservedHistory.eventCount_eq_zero_of_horizon_zero (T.history 0).toHistory
      (by simpa using T.horizon_eq 0)
  have hlast : Fin.last (T.history 0).toHistory.eventCount =
      (0 : Fin ((T.history 0).toHistory.eventCount + 1)) :=
    Fin.ext (by simpa using hcount)
  rw [EventData.ObservedHistory.IsExtinctAtHorizon, hlast] at h
  exact h.false (T.initial 0).initial_nonempty.some

end RetainedCoreObservationTower

theorem not_atZero_toHistory_isExtinctAtHorizon (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [Nonempty P.Carrier]
    (g : P.Metric) : ¬ (Surgery.Topology.RetainedCoreHistory.atZero P g).toHistory.IsExtinctAtHorizon := by
  intro h
  have hstage : (Surgery.Topology.RetainedCoreHistory.atZero P g).toHistory.stage
      (Fin.last (Surgery.Topology.RetainedCoreHistory.atZero P g).toHistory.eventCount) = P := rfl
  rw [EventData.ObservedHistory.IsExtinctAtHorizon, hstage] at h
  exact h.false (inferInstance : Nonempty P.Carrier).some

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Families

end

end RetainedCoreExtinctionLevelMerge
