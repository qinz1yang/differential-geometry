module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.GeneralPrefixExtension

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

structure IntegerHistory (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (n : ℕ) where
  history : RetainedCoreHistory.{u}
  initial : InitialIdentification P g history.toHistory
  horizon_eq : history.horizon = (n : ℝ)
  control : HistoryEventControl history

def IntegerHistory.atZero (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    IntegerHistory P g 0 where
  history := RetainedCoreHistory.atZero P g
  initial := InitialIdentification.atZero P g
  horizon_eq := by simp
  control := fun i => Fin.elim0 i

theorem integer_extension {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {n : ℕ} (L : IntegerHistory P g n) :
    ∃ R : IntegerHistory P g (n+1), L.initial.IsPrefixOf R.initial := by
  have ht : L.history.horizon < ((n+1 : ℕ) : ℝ) := by
    rw [L.horizon_eq]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨J,A,hj,ha,hc,-⟩ :=
    general_controlled_history_extension P g L.history L.initial L.control ((n+1 : ℕ) : ℝ) ht
  exact ⟨⟨J,A,hj,hc⟩,ha⟩

def nextIntegerHistory {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {n : ℕ} (L : IntegerHistory P g n) : IntegerHistory P g (n+1) :=
  Classical.choose (integer_extension L)

theorem nextIntegerHistory_prefix {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {n : ℕ} (L : IntegerHistory P g n) : L.initial.IsPrefixOf (nextIntegerHistory L).initial :=
  Classical.choose_spec (integer_extension L)

def IntegerHistory.chain (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    (n : ℕ) → IntegerHistory P g n
  | 0 => IntegerHistory.atZero P g
  | n+1 => nextIntegerHistory (IntegerHistory.chain P g n)

def retainedCoreTower (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    RetainedCoreObservationTower P g where
  history := fun n => (IntegerHistory.chain P g n).history
  horizon_eq := fun n => (IntegerHistory.chain P g n).horizon_eq
  initial := fun n => (IntegerHistory.chain P g n).initial
  successor := fun n => by
    have hp := (nextIntegerHistory_prefix (IntegerHistory.chain P g n)).1.presentation
    simpa only [IntegerHistory.chain, (IntegerHistory.chain P g n).horizon_eq] using hp
  initial_successor := fun n => (nextIntegerHistory_prefix (IntegerHistory.chain P g n)).2.symm

theorem retainedCoreTower_control (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (n : ℕ) : HistoryEventControl ((retainedCoreTower P g).history n) :=
  (IntegerHistory.chain P g n).control

theorem retainedCoreTower_geometry (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (n : ℕ) (i : Fin ((retainedCoreTower P g).history n).eventCount) :
    DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry
      (((retainedCoreTower P g).history n).coreEvent i).toMetricCutCapEvent :=
  controlled_event_geometry _ (retainedCoreTower_control P g n i)

theorem retainedCoreTower_locally_finite (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    (g : P.Metric) (a b : ℝ) :
    ((retainedCoreTower P g).toObservationTower.eventTimes ∩ Icc a b).Finite :=
  (retainedCoreTower P g).toObservationTower.eventTimes_finite_Icc a b

theorem general_late_prefix_with_initial (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (B : ℝ) :
    let T := (retainedCoreTower P g).toObservationTower
    ∃ (t : ℝ) (ht : 0 < t), B < t ∧ t ∉ T.eventTimes ∧
      (T.observe t ht.le).time (Fin.last (T.observe t ht.le).eventCount) < t ∧
      Nonempty (InitialIdentification P g (T.observe t ht.le)) :=
  DifferentialGeometry.RicciFlow.Surgery.late_prefix_with_initial _ B

theorem general_late_nonempty_or_absorbing_empty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    (g : P.Metric) :
    let T := (retainedCoreTower P g).toObservationTower
    (∃ (a : ℝ) (_ha : 0 ≤ a),
      (∀ (b : ℝ) (hb : 0 ≤ b), a ≤ b →
        IsEmpty ((T.observe b hb).stage (Fin.last (T.observe b hb).eventCount)).Carrier) ∧
      (∀ s ∈ T.eventTimes, s ≤ a)) ∨
    (∀ B : ℝ, ∃ (t : ℝ) (ht : 0 < t), B < t ∧ t ∉ T.eventTimes ∧
      (T.observe t ht.le).time (Fin.last (T.observe t ht.le).eventCount) < t ∧
      Nonempty ((T.observe t ht.le).stage (Fin.last (T.observe t ht.le).eventCount)).Carrier) :=
  DifferentialGeometry.RicciFlow.Surgery.late_nonempty_or_absorbing_empty _

end DifferentialGeometry.RicciFlow.Surgery
