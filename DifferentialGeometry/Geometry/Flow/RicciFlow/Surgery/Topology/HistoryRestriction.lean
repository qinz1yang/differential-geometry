module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction.Defs

public section

noncomputable section
open Set
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem activeStage_mono : Monotone H.activeStage := by
  intro t s hts
  exact H.le_activeStage s _ ((H.activeStage_time_le t).trans hts)

theorem activeStage_at_time (j : Fin (H.eventCount + 1)) :
    H.activeStage ⟨H.time j, H.time_nonneg j, H.time_le_horizon_at j⟩ = j := by
  apply le_antisymm
  · exact H.time_strictMono.le_iff_le.mp (H.activeStage_time_le _)
  · exact H.le_activeStage _ j le_rfl

theorem activeStage_at_horizon :
    H.activeStage ⟨H.horizon, H.horizon_nonneg, le_rfl⟩ = Fin.last H.eventCount := by
  apply le_antisymm (Fin.le_last _)
  exact H.le_activeStage _ _ H.time_le_horizon

theorem lt_time_succ_of_activeStage_eq
    (s : Icc (0 : ℝ) H.horizon) :
    ∀ e : Fin H.eventCount, H.activeStage s = e.castSucc → (s : ℝ) < H.time e.succ := by
  intro e he
  have hlt : (H.activeStage s : ℕ) < H.eventCount := by
    rw [he]
    exact e.isLt
  have h := H.activeStage_before_next s hlt
  have heq : (⟨(H.activeStage s : ℕ) + 1, by omega⟩ : Fin (H.eventCount + 1)) = e.succ := by
    apply Fin.ext
    simp only [he, Fin.val_castSucc, Fin.val_succ]
  rwa [heq] at h

@[simp] theorem activeStage_stageTime (j : Fin (H.eventCount + 1)) :
    H.activeStage (H.stageTime j) = j := H.activeStage_at_time j

theorem activeStage_eq_of_maximal (t : Icc (0 : ℝ) H.horizon)
    (j : Fin (H.eventCount + 1)) (hj : H.time j ≤ t.1)
    (hmax : ∀ k : Fin (H.eventCount + 1), H.time k ≤ t.1 → k ≤ j) :
    H.activeStage t = j :=
  le_antisymm (hmax _ (H.activeStage_time_le t)) (H.le_activeStage t j hj)

@[simp] theorem restrict_horizon (t : Icc (0 : ℝ) H.horizon) :
    (H.restrict t).horizon = t.1 := rfl

@[simp] theorem restrict_eventCount (t : Icc (0 : ℝ) H.horizon) :
    (H.restrict t).eventCount = (H.activeStage t).val := rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

@[simp] theorem restrict_stage_zero (t : Icc (0 : ℝ) H.horizon) :
    (H.restrict t).stage 0 = H.stage 0 := rfl

@[simp] theorem restrict_initialMetric_zero (t : Icc (0 : ℝ) H.horizon) :
    (H.restrict t).initialMetric 0 = H.initialMetric 0 := rfl

theorem restrict_event (t : Icc (0 : ℝ) H.horizon) (i : Fin (H.restrict t).eventCount) :
    HEq ((H.restrict t).event i)
      (H.event (Fin.castLE (Nat.le_of_lt_succ (H.activeStage t).isLt) i)) := HEq.rfl

theorem event_reached_iff (t : Icc (0 : ℝ) H.horizon) (i : Fin H.eventCount) :
    H.time i.succ ≤ t.1 ↔ i.val < (H.activeStage t).val := by
  constructor
  · intro hi
    have hh := H.le_activeStage t i.succ hi
    change i.val + 1 ≤ (H.activeStage t).val at hh
    omega
  · intro hi
    apply le_trans (H.time_strictMono.monotone ?_) (H.activeStage_time_le t)
    change i.val + 1 ≤ (H.activeStage t).val
    omega

theorem restrict_eventTimes (t : Icc (0 : ℝ) H.horizon) :
    (H.restrict t).eventTimes = H.eventTimes ∩ Ioc 0 t.1 := by
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    let j : Fin H.eventCount := Fin.castLE (Nat.le_of_lt_succ (H.activeStage t).isLt) i
    refine ⟨⟨j, rfl⟩, ?_, ?_⟩
    · change 0 < H.time j.succ
      rw [← H.time_zero]
      exact H.time_strictMono (by change 0 < j.val + 1; omega)
    · exact (H.event_reached_iff t j).mpr i.isLt
  · rintro ⟨⟨i, rfl⟩, ht⟩
    exact ⟨⟨i.val, (H.event_reached_iff t i).mp ht.2⟩, rfl⟩

theorem edist_congr_idx {m m' : Fin (H.eventCount + 1)}
    (h : m = m') (v : ℝ) {a b : (H.stage m).Carrier} {a' b' : (H.stage m').Carrier}
    (ha : HEq a a') (hb : HEq b b') :
    DifferentialGeometry.riemannianEDistOf (H.stageMetric m v) a b =
      DifferentialGeometry.riemannianEDistOf (H.stageMetric m' v) a' b' := by
  subst h
  cases ha
  cases hb
  rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.InitialIdentification

universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {H : ObservedHistory.{u}}

@[simp] theorem restrict_map (A : InitialIdentification P g H) (t : Icc (0 : ℝ) H.horizon) :
    (A.restrict t).map = A.map := rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology.InitialIdentification
