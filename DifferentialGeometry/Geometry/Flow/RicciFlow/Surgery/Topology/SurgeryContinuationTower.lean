module

public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreExtinctHistory

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private def scaffoldDeepRadius : ℝ :=
  min (min (DifferentialGeometry.Geometry.Neck.standardCapL / 2) (DifferentialGeometry.Geometry.Neck.standardCapRadiusOfZ (-2) / 2)) (1 / 2)

private theorem scaffoldDeepRadius_pos : 0 < scaffoldDeepRadius :=
  lt_min (lt_min (half_pos DifferentialGeometry.Geometry.Neck.standardCapL_pos) (half_pos (Function.invFun
    DifferentialGeometry.Geometry.Neck.standardCapConformalCoordinate (-2 : ℝ)).2)) (by norm_num)

private def standardCapScaffoldWitness : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold where
  collarLength := 1
  collar_pos := one_pos
  positiveRadius := scaffoldDeepRadius / 2
  deepRadius := scaffoldDeepRadius
  positiveRadius_pos := half_pos scaffoldDeepRadius_pos
  positive_lt_deep := half_lt_self scaffoldDeepRadius_pos
  deep_lt_one := (min_le_right _ _).trans_lt (by norm_num)
  deep_lt_cap := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt
    (half_lt_self DifferentialGeometry.Geometry.Neck.standardCapL_pos)
  deep_tip_side := by
    rw [mul_one]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
      (half_lt_self (Function.invFun DifferentialGeometry.Geometry.Neck.standardCapConformalCoordinate (-2 : ℝ)).2)

theorem nonempty_cutoffParameters : Nonempty CutoffParameters :=
  ⟨{ delta := fun _ => 1 / 2
     neckRadius := fun _ => 1
     protectedRadius := fun _ => 1
     delta_pos := fun _ _ => by norm_num
     delta_lt_one := fun _ _ => by norm_num
     neckRadius_pos := fun _ _ => one_pos
     protectedRadius_pos := fun _ _ => one_pos
     fixed := standardCapScaffoldWitness
     modelRadius := 1
     modelRadius_pos := one_pos
     modelOrder := 0
     modelAccuracy := 1
     modelAccuracy_pos := one_pos
     recenterConstant := 4
     recenterConstant_ge_four := le_rfl }⟩

def HasSurgeryContinuationTower (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (T : RetainedCoreObservationTower P g) (parameters : ℝ → CutoffParameters)
    (_cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.toObservationTower.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.toObservationTower.observe b hb.le) i (parameters b)),
    T.hasBoundaryFrameReversing ∧ T.hasPoincareStandardDiscarded

namespace ObservationTower

theorem eventCount_observe_natCast {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (n : ℕ) :
    (T.observe (n : ℝ) (Nat.cast_nonneg n)).eventCount = (T.history n).eventCount := by
  have h0 := (T.observe_eq_atIndex n (n : ℝ) (Nat.cast_nonneg n)
    le_rfl).count_eq
  have h1 : (T.atIndex n (n : ℝ) (Nat.cast_nonneg n) le_rfl).eventCount =
      ((T.history n).restrict ⟨(T.history n).horizon, (T.history n).horizon_nonneg,
        le_rfl⟩).eventCount :=
    congrArg (fun t : Icc (0 : ℝ) (T.history n).horizon =>
      ((T.history n).restrict t).eventCount) (Subtype.ext (T.horizon_eq n).symm)
  have h2 : ((T.history n).restrict ⟨(T.history n).horizon, (T.history n).horizon_nonneg,
      le_rfl⟩).eventCount = (T.history n).eventCount := by
    rw [EventData.ObservedHistory.restrict_eventCount, EventData.ObservedHistory.activeStage_at_horizon]
    rfl
  exact h0.trans (h1.trans h2)

theorem eventCount_observe_eq_zero {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (h : ∀ n : ℕ, (T.history n).eventCount = 0)
    (b : ℝ) (hb : 0 ≤ b) : (T.observe b hb).eventCount = 0 := by
  rw [ObservationTower.observe, ObservationTower.atIndex, EventData.ObservedHistory.restrict_eventCount]
  have hbound := Fin.isLt ((T.history (Nat.ceil b)).activeStage
    ⟨b, hb, by rw [T.horizon_eq]; exact Nat.le_ceil b⟩)
  have hzero : (T.history (Nat.ceil b)).eventCount = 0 := h (Nat.ceil b)
  omega

end ObservationTower

namespace RetainedCoreHistory

def ofClosedSlab {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (g : P.Metric) {T : ℝ} (hT : 0 < T)
    (S : P.ClosedSlab 0 T) (hS : S.flow.metric 0 = g) : RetainedCoreHistory.{u} where
  horizon := T
  horizon_nonneg := hT.le
  eventCount := 0
  time := fun _ => 0
  time_strictMono := by
    intro i j hij
    omega
  time_zero := rfl
  time_le_horizon := by simpa using hT.le
  stage := fun _ => P
  initialMetric := fun _ => g
  coreEvent i := Fin.elim0 i
  event_initial i := Fin.elim0 i
  event_output i := Fin.elim0 i
  finalSlab := fun _ => S
  horizon_slab_initial_metric := fun _ => hS

end RetainedCoreHistory

namespace RetainedCoreObservationTower

def EventFree {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) : Prop :=
  ∀ n : ℕ, (T.history n).eventCount = 0

def HasUniformCutoffRecordsAt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (parameters : ℝ → CutoffParameters) : Prop :=
  Nonempty (∀ (b : ℝ) (hb : 0 < b)
    (i : Fin (T.toObservationTower.observe b hb.le).eventCount),
    GeometricCutoffRecord (T.toObservationTower.observe b hb.le) i (parameters b))

def HasUniformCutoffRecords {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) : Prop :=
  ∃ parameters : ℝ → CutoffParameters, T.HasUniformCutoffRecordsAt parameters

theorem eventCount_observe_eq_zero {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (h : T.EventFree) (b : ℝ) (hb : 0 ≤ b) :
    (T.toObservationTower.observe b hb).eventCount = 0 :=
  ObservationTower.eventCount_observe_eq_zero T.toObservationTower (fun n => h n) b hb

theorem eventFree_iff_observe_eventCount_eq_zero {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) :
    T.EventFree ↔ ∀ (b : ℝ) (hb : 0 ≤ b),
      (T.toObservationTower.observe b hb).eventCount = 0 := by
  constructor
  · intro h b hb
    exact T.eventCount_observe_eq_zero h b hb
  · intro h n
    have hobs := h (n : ℝ) (Nat.cast_nonneg n)
    rwa [ObservationTower.eventCount_observe_natCast] at hobs

theorem history_zero_eventCount {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) : (T.history 0).eventCount = 0 :=
  EventData.ObservedHistory.eventCount_eq_zero_of_horizon_zero (T.history 0).toHistory
    (by simpa using T.horizon_eq 0)

theorem hasBoundaryFrameReversing_of_eventFree {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (h : T.EventFree) :
    T.hasBoundaryFrameReversing := by
  intro n j
  have hzero : (T.history n).eventCount = 0 := h n
  rw [hzero] at j
  exact Fin.elim0 j

theorem hasPoincareStandardDiscarded_of_eventFree {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} (T : RetainedCoreObservationTower P g) (h : T.EventFree) :
    T.hasPoincareStandardDiscarded := by
  intro n j
  have hzero : (T.history n).eventCount = 0 := h n
  rw [hzero] at j
  exact Fin.elim0 j

theorem hasUniformCutoffRecordsAt_of_eventFree {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (h : T.EventFree)
    (parameters : ℝ → CutoffParameters) : T.HasUniformCutoffRecordsAt parameters :=
  ⟨fun b hb i => Fin.elim0 (T.eventCount_observe_eq_zero h b hb.le ▸ i)⟩

theorem hasUniformCutoffRecords_of_eventFree {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (h : T.EventFree) :
    T.HasUniformCutoffRecords :=
  ⟨fun _ => Classical.choice nonempty_cutoffParameters,
    T.hasUniformCutoffRecordsAt_of_eventFree h _⟩

end RetainedCoreObservationTower

namespace GeometricCutoffRecord

def ofUniformCutoffRecords {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {T : RetainedCoreObservationTower P g} (h : T.HasUniformCutoffRecords)
    (b : ℝ) (hb : 0 < b)
    (i : Fin (T.toObservationTower.observe b hb.le).eventCount) :
    GeometricCutoffRecord (T.toObservationTower.observe b hb.le) i (Classical.choose h b) :=
  Classical.choice (Classical.choose_spec h) b hb i

end GeometricCutoffRecord

def HasEventFreeSurgeryTower (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ T : RetainedCoreObservationTower P g, T.EventFree

theorem hasSurgeryContinuationTower_of_eventFree
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (h : HasEventFreeSurgeryTower P g) :
    HasSurgeryContinuationTower P g := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨parameters, hrecords⟩ := T.hasUniformCutoffRecords_of_eventFree hT
  exact ⟨T, parameters, Classical.choice hrecords, T.hasBoundaryFrameReversing_of_eventFree hT,
    T.hasPoincareStandardDiscarded_of_eventFree hT⟩

theorem hasSurgeryContinuationTower_iff
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    HasSurgeryContinuationTower P g ↔
      ∃ T : RetainedCoreObservationTower P g,
        T.HasUniformCutoffRecords ∧ T.hasBoundaryFrameReversing ∧
          T.hasPoincareStandardDiscarded := by
  constructor
  · rintro ⟨T, parameters, cutoff, hbfr, hctrl⟩
    exact ⟨T, ⟨parameters, ⟨cutoff⟩⟩, hbfr, hctrl⟩
  · rintro ⟨T, ⟨parameters, hrecords⟩, hbfr, hctrl⟩
    exact ⟨T, parameters, Classical.choice hrecords, hbfr, hctrl⟩

theorem hasSurgeryContinuationTower_of_uniformCutoffRecords
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : RetainedCoreObservationTower P g)
    (hrecords : T.HasUniformCutoffRecords) (hbfr : T.hasBoundaryFrameReversing)
    (hctrl : T.hasPoincareStandardDiscarded) : HasSurgeryContinuationTower P g :=
  (hasSurgeryContinuationTower_iff P g).mpr ⟨T, hrecords, hbfr, hctrl⟩

theorem hasEventFreeSurgeryTower_of_isEmpty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    [IsEmpty P.Carrier] (g : P.Metric) : HasEventFreeSurgeryTower P g :=
  ⟨RetainedCoreObservationTower.empty P g, fun n =>
    RetainedCoreObservationTower.empty_eventCount P g n⟩

theorem hasUniformCutoffRecords_empty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [IsEmpty P.Carrier]
    (g : P.Metric) :
    (RetainedCoreObservationTower.empty P g).HasUniformCutoffRecords :=
  RetainedCoreObservationTower.hasUniformCutoffRecords_of_eventFree _
    (fun n => RetainedCoreObservationTower.empty_eventCount P g n)

end DifferentialGeometry.RicciFlow.Surgery.Topology
