import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawPrefixFineRecordsPortC11P
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryExtension

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem event_index_lt_of_birth_le_prefix_horizon
    {H J : ObservedHistory.{u}} (hprefix : H.IsPrefixOf J)
    (j : Fin J.eventCount) (hj : J.time j.succ ≤ H.horizon) :
    j.val < H.eventCount := by
  let t : Icc (0 : ℝ) J.horizon :=
    ⟨H.horizon, H.horizon_nonneg, hprefix.horizon_le⟩
  have hstage : j.succ ≤ J.activeStage t := J.le_activeStage t j.succ hj
  have hcount : (J.activeStage t).val = H.eventCount := hprefix.presentation.count_eq
  have hindex : j.val + 1 ≤ (J.activeStage t).val := hstage
  omega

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
  obtain ⟨N, hTN⟩ := exists_nat_gt Tmax
  refine ⟨N, hTN, ?_⟩
  intro n hNn
  dsimp only
  intro j hj
  have hh : (F.tower.history N).toHistory.horizon ≤
      (F.tower.history n).toHistory.horizon := by
    change (F.tower.history N).horizon ≤ (F.tower.history n).horizon
    rw [F.tower.horizon_eq, F.tower.horizon_eq]
    exact_mod_cast hNn
  have hprefix : (F.tower.history N).toHistory.IsPrefixOf
      (F.tower.history n).toHistory := by
    refine ⟨hh, ?_⟩
    have ht : (⟨(F.tower.history N).toHistory.horizon,
        (F.tower.history N).toHistory.horizon_nonneg, hh⟩ :
        Icc (0 : ℝ) (F.tower.history n).toHistory.horizon) =
        ⟨(N : ℝ), Nat.cast_nonneg N, by
          change (N : ℝ) ≤ (F.tower.history n).horizon
          rw [F.tower.horizon_eq]
          exact_mod_cast hNn⟩ := Subtype.ext (F.tower.horizon_eq N)
    rw [ht]
    exact F.tower.toObservationTower.integer_restrict N n hNn
  apply exists_unique_original_event_of_birth_le_prefix_horizon
    (rawPrefixOfLE F step N n hNn) hprefix j
  rw [F.tower.horizon_eq]
  exact hj.trans hTN.le

end DifferentialGeometry.RicciFlow.Surgery
