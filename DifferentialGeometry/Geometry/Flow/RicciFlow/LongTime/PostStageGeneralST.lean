import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PostStageStaticST
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem stageMetric_time_ST (H : ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) :
    H.stageMetric j (H.time j) = H.initialMetric j := by
  cases j using Fin.lastCases with
  | last =>
    by_cases h : H.time (Fin.last H.eventCount) < H.horizon
    · simp only [ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left h]
      exact H.final_initial h
    · simp only [ObservedHistory.stageMetric, Fin.lastCases_last, h, dite_false]
  | cast i =>
    simp only [ObservedHistory.stageMetric, Fin.lastCases_castSucc]
    exact H.event_initial i

theorem restrict_stageMetric_last_heq_gen_ST (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) :
    HEq ((H.restrict t).stageMetric (Fin.last (H.restrict t).eventCount) t.1)
      (H.stageMetric (H.activeStage t) t.1) := by
  by_cases hlt : H.time (H.activeStage t) < t.1
  · exact restrict_stageMetric_last_heq_ST H t hlt
  · have heq : H.time (H.activeStage t) = t.1 :=
      le_antisymm (H.activeStage_time_le t) (not_lt.mp hlt)
    have hf : ¬ (H.restrict t).time (Fin.last (H.restrict t).eventCount) <
        (H.restrict t).horizon := hlt
    have key : H.stageMetric (H.activeStage t) t.1 = H.initialMetric (H.activeStage t) := by
      rw [← heq]
      exact stageMetric_time_ST H _
    rw [key]
    simp only [ObservedHistory.stageMetric, Fin.lastCases_last, hf, dite_false]
    exact HEq.rfl

theorem postMetric_heq_history_gen_ST (O : ObservationTower P g) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (htn : t ≤ n) :
    HEq (postMetric O t)
      ((O.history n).stageMetric ((O.history n).activeStage (timeIn_ST O n ht htn)) t) := by
  refine (postMetric_heq_observe_ST O ht).trans ?_
  have R := O.observe_eq_atIndex n t ht htn
  have hj : Fin.cast (congrArg (· + 1) R.count_eq) (Fin.last (O.observe t ht).eventCount) =
      Fin.last (O.atIndex n t ht htn).eventCount := Fin.ext R.count_eq
  have hdom : t ∈ (O.observe t ht).stageDomain (Fin.last (O.observe t ht).eventCount) := by
    simp only [ObservedHistory.stageDomain, Fin.lastCases_last]
    exact ⟨(O.observe t ht).time_le_horizon, le_rfl⟩
  refine (R.metric_heq _ t hdom).trans ?_
  rw [hj]
  exact restrict_stageMetric_last_heq_gen_ST (O.history n) (timeIn_ST O n ht htn)

theorem postStage_eq_activeStage_ST (O : ObservationTower P g) (n : ℕ)
    (t : Icc (0 : ℝ) (O.history n).horizon) :
    postStage O t.1 = (O.history n).stageAt t := by
  have htn : t.1 ≤ n := t.2.2.trans (O.horizon_eq n).le
  exact postStage_eq_history_ST O n t.2.1 htn

theorem postMetric_heq_stageMetric_ST (O : ObservationTower P g) (n : ℕ)
    (t : Icc (0 : ℝ) (O.history n).horizon) :
    HEq (postMetric O t.1)
      ((O.history n).stageMetric ((O.history n).activeStage t) t.1) := by
  have htn : t.1 ≤ n := t.2.2.trans (O.horizon_eq n).le
  exact postMetric_heq_history_gen_ST O n t.2.1 htn

theorem postStage_eq_stageAt_tower_ST (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ)
    (t : Icc (0 : ℝ) (F.tower.history n).horizon) :
    postStage F.observation t.1 = (F.tower.history n).toHistory.stageAt t :=
  postStage_eq_activeStage_ST F.observation n t

theorem postMetric_heq_stageMetric_tower_ST (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ)
    (t : Icc (0 : ℝ) (F.tower.history n).horizon) :
    HEq (postMetric F.observation t.1)
      ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage t) t.1) :=
  postMetric_heq_stageMetric_ST F.observation n t

theorem inner_eq_of_heq_ST {S S' : OrientedThreeStage.{u}} (h : S = S') {m : S.Metric}
    {m' : S'.Metric} (hm : HEq m m') (x : S.Carrier) (v w : TangentSpace ThreeModel x) :
    m.inner x v w = m'.inner (cast (congrArg OrientedThreeStage.Carrier h) x) v w := by
  subst h
  rw [eq_of_heq hm]
  rfl

theorem postMetric_inner_eq_stageMetric_ST (O : ObservationTower P g) (n : ℕ)
    (t : Icc (0 : ℝ) (O.history n).horizon) (x : (postStage O t.1).Carrier)
    (v w : TangentSpace ThreeModel x) :
    (postMetric O t.1).inner x v w =
      ((O.history n).stageMetric ((O.history n).activeStage t) t.1).inner
        (cast (congrArg OrientedThreeStage.Carrier (postStage_eq_activeStage_ST O n t)) x) v w :=
  inner_eq_of_heq_ST (postStage_eq_activeStage_ST O n t) (postMetric_heq_stageMetric_ST O n t)
    x v w

end DifferentialGeometry.RicciFlow.LongTime
