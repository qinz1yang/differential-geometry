import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawPrefixFineRecordsPort
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.FinitePrefix

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem event_index_lt_of_birth_le_prefix_horizon
    {H J : ObservedHistory.{u}} (hprefix : H.IsPrefixOf J)
    (j : Fin J.eventCount) (hj : J.time j.succ ≤ H.horizon) :
    j.val < H.eventCount :=
  DifferentialGeometry.RicciFlow.Surgery.Topology.event_index_lt_of_isPrefix hprefix j hj

theorem event_index_lt_of_birth_le_prefix_horizon._proof_1_1
    {H J : ObservedHistory.{u}} (hprefix : H.IsPrefixOf J) (j : Fin J.eventCount)
    (hcount : (J.activeStage
      ⟨H.horizon, H.horizon_nonneg, hprefix.horizon_le⟩).val = H.eventCount)
    (hindex : j.val + 1 ≤
      (J.activeStage ⟨H.horizon, H.horizon_nonneg, hprefix.horizon_le⟩).val)
    (hnot : ¬ j.val < H.eventCount) : False :=
  hnot (Nat.lt_of_succ_le (by
    simpa only [Nat.succ_eq_add_one] using hindex.trans_eq hcount))

theorem exists_unique_original_event_of_birth_le_prefix_horizon
    {H J : RetainedCoreHistory.{u}} (I : RawInitialPrefix H J)
    (hprefix : H.toHistory.IsPrefixOf J.toHistory)
    (j : Fin J.eventCount) (hj : J.time j.succ ≤ H.horizon) :
    ∃! i : Fin H.eventCount, i.castLE I.count_le = j := by
  let i : Fin H.eventCount :=
    ⟨j.val, event_index_lt_of_birth_le_prefix_horizon hprefix j hj⟩
  refine ⟨i, Fin.ext rfl, ?_⟩
  intro i' hi'
  apply Fin.ext
  have hval := congrArg Fin.val hi'
  exact hval

private theorem metric_data_of_retained_event_heq
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (E : RetainedCoreEvent P Q a s) (E' : RetainedCoreEvent P' Q' a' s')
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E) :
    (∀ v : ℝ, HEq (E'.incoming.flow.base.metric v) (E.incoming.flow.base.metric v)) ∧
    HEq E'.terminal.metric E.terminal.metric ∧ HEq E'.outputMetric E.outputMetric := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact ⟨fun _ => HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem raw_prefix_incoming_metric_data
    {H J : RetainedCoreHistory.{u}} (I : RawInitialPrefix H J)
    (i : Fin H.eventCount) :
    (∀ v : ℝ, HEq ((J.toHistory.event (i.castLE I.count_le)).incoming.flow.base.metric v)
      ((H.toHistory.event i).incoming.flow.base.metric v)) ∧
    HEq (J.toHistory.event (i.castLE I.count_le)).terminal.metric
      (H.toHistory.event i).terminal.metric ∧
    HEq (J.toHistory.event (i.castLE I.count_le)).outputMetric
      (H.toHistory.event i).outputMetric := by
  exact metric_data_of_retained_event_heq
    (H.coreEvent i) (J.coreEvent (i.castLE I.count_le))
    (I.stage_eq i.castSucc) (I.stage_eq i.succ)
    (I.time_eq i.castSucc) (I.time_eq i.succ) (I.event_heq i)

theorem raw_prefix_original_event_data
    {H J : RetainedCoreHistory.{u}} (I : RawInitialPrefix H J)
    (i : Fin H.eventCount) {p : CutoffParameters}
    (R : GeometricCutoffRecord H.toHistory i p) :
    J.time (i.castLE I.count_le).castSucc = H.time i.castSucc ∧
    J.time (i.castLE I.count_le).succ = H.time i.succ ∧
    J.stage (i.castLE I.count_le).castSucc = H.stage i.castSucc ∧
    J.stage (i.castLE I.count_le).succ = H.stage i.succ ∧
    (∀ v : ℝ, HEq ((J.toHistory.event (i.castLE I.count_le)).incoming.flow.base.metric v)
      ((H.toHistory.event i).incoming.flow.base.metric v)) ∧
    HEq (J.toHistory.event (i.castLE I.count_le)).terminal.metric
      (H.toHistory.event i).terminal.metric ∧
    HEq (J.toHistory.event (i.castLE I.count_le)).outputMetric
      (H.toHistory.event i).outputMetric ∧
    HEq (I.transportRecord R).nominalRadius R.nominalRadius ∧
    HEq (I.transportRecord R).delta R.delta ∧
    HEq (I.transportRecord R).order R.order ∧
    HEq (I.transportRecord R).neck R.neck ∧
    HEq (I.transportRecord R).static R.static := by
  obtain ⟨hincoming, hterminal, houtput⟩ := raw_prefix_incoming_metric_data I i
  exact ⟨I.time_eq i.castSucc, I.time_eq i.succ, I.stage_eq i.castSucc,
    I.stage_eq i.succ, hincoming, hterminal, houtput, I.transportRecord_preserves R⟩

theorem exists_fixed_history_for_bounded_event_queries
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (step : ∀ n, RawInitialPrefix (F.tower.history n) (F.tower.history (n + 1)))
    (Tmax : ℝ) :
    ∃ N : ℕ, Tmax < (N : ℝ) ∧
      ∀ (n : ℕ) (hNn : N ≤ n),
        let I := rawPrefixOfLE F step N n hNn;
        ∀ (j : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time j.succ ≤ Tmax →
          ∃! i : Fin (F.tower.history N).eventCount, i.castLE I.count_le = j := by
  have hmono : ∀ m n, m ≤ n →
      (F.tower.history m).toHistory.IsPrefixOf (F.tower.history n).toHistory := by
    intro m n hmn
    have hh : (F.tower.history m).toHistory.horizon ≤
        (F.tower.history n).toHistory.horizon := by
      change (F.tower.history m).horizon ≤ (F.tower.history n).horizon
      rw [F.tower.horizon_eq, F.tower.horizon_eq]
      exact_mod_cast hmn
    refine ⟨hh, ?_⟩
    have ht : (⟨(F.tower.history m).toHistory.horizon,
        (F.tower.history m).toHistory.horizon_nonneg, hh⟩ :
        Icc (0 : ℝ) (F.tower.history n).toHistory.horizon) =
        ⟨(m : ℝ), Nat.cast_nonneg m, by
          change (m : ℝ) ≤ (F.tower.history n).horizon
          rw [F.tower.horizon_eq]
          exact_mod_cast hmn⟩ := Subtype.ext (F.tower.horizon_eq m)
    rw [ht]
    exact F.tower.toObservationTower.integer_restrict m n hmn
  have hhorizon : ∀ n : ℕ, (F.tower.history n).toHistory.horizon = (n : ℝ) :=
    fun n => F.tower.horizon_eq n
  obtain ⟨N, hTN, hprefix⟩ :=
    DifferentialGeometry.RicciFlow.Surgery.Topology.exists_prefix_containing_events_before
      hmono hhorizon Tmax
  refine ⟨N, hTN, ?_⟩
  intro n hNn
  dsimp only
  intro j hj
  obtain ⟨i, hi, huniq⟩ := hprefix n hNn j hj
  refine ⟨i, ?_, ?_⟩
  · apply Fin.ext
    simpa using congrArg Fin.val hi
  · intro i' hi'
    exact huniq i' (by
      apply Fin.ext
      simpa using congrArg Fin.val hi')

end DifferentialGeometry.RicciFlow.Surgery
