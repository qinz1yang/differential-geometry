module

public import Mathlib.Order.Interval.Set.Infinite
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.BackwardBallCapture

public section

noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u})

theorem restrict_activeStage (a : Icc (0 : ℝ) H.horizon)
    (t : Icc (0 : ℝ) (H.restrict a).horizon) :
    Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (H.activeStage a).isLt) 1)
      ((H.restrict a).activeStage t) =
      H.activeStage ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩ := by
  symm
  apply H.activeStage_eq_of_maximal
  · exact (H.restrict a).activeStage_time_le t
  · intro k hk
    have hka : k ≤ H.activeStage a := H.le_activeStage a k (hk.trans t.2.2)
    let k' : Fin ((H.restrict a).eventCount + 1) :=
      ⟨k.val, by
        change k.val < (H.activeStage a).val + 1
        exact Nat.lt_succ_of_le hka⟩
    have hk' : (H.restrict a).time k' ≤ t.1 := hk
    exact (H.restrict a).le_activeStage t k' hk'

theorem restrict_stageAt (a : Icc (0 : ℝ) H.horizon)
    (t : Icc (0 : ℝ) (H.restrict a).horizon) :
    (H.restrict a).stageAt t = H.stageAt ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩ :=
  congrArg H.stage (H.restrict_activeStage a t)

theorem stageMetric_initial (j : Fin (H.eventCount + 1)) :
    H.stageMetric j (H.time j) = H.initialMetric j := by
  cases j using Fin.lastCases with
  | last =>
    simp only [stageMetric, Fin.lastCases_last]
    split_ifs with h
    · exact H.final_initial h
    · rfl
  | cast i =>
    simpa only [stageMetric, Fin.lastCases_castSucc] using H.event_initial i

theorem restrict_restrict_eventCount (a : Icc (0 : ℝ) H.horizon)
    (t : Icc (0 : ℝ) (H.restrict a).horizon) :
    ((H.restrict a).restrict t).eventCount =
      (H.restrict ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩).eventCount :=
  congrArg Fin.val (H.restrict_activeStage a t)

theorem restrict_horizon_eventCount :
    (H.restrict ⟨H.horizon, H.horizon_nonneg, le_rfl⟩).eventCount = H.eventCount := by
  change (H.activeStage ⟨H.horizon, H.horizon_nonneg, le_rfl⟩).val = H.eventCount
  rw [H.activeStage_at_horizon]
  rfl

theorem restrict_stageMetric (a : Icc (0 : ℝ) H.horizon)
    (j : Fin ((H.restrict a).eventCount + 1))
    (τ : ℝ) (hτ : τ ∈ (H.restrict a).stageDomain j) :
    HEq ((H.restrict a).stageMetric j τ)
      (H.stageMetric
        (Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (H.activeStage a).isLt) 1) j) τ) := by
  cases j using Fin.lastCases with
  | cast i =>
    change HEq ((H.restrict a).stageMetric i.castSucc τ)
      (H.stageMetric (Fin.castLE (Nat.le_of_lt_succ (H.activeStage a).isLt) i).castSucc τ)
    simp only [stageMetric, Fin.lastCases_castSucc]
    rfl
  | last =>
    simp only [stageDomain, Fin.lastCases_last, Set.mem_Icc] at hτ
    simp only [stageMetric, Fin.lastCases_last]
    change H.time (H.activeStage a) ≤ τ ∧ τ ≤ a.1 at hτ
    change HEq
      ((if h : H.time (H.activeStage a) < a.1 then
        (H.closedPrefixAt a h).flow.metric
      else fun _ => H.initialMetric (H.activeStage a)) τ)
      (H.stageMetric (H.activeStage a) τ)
    split_ifs with h
    · exact heq_of_eq (H.closedPrefixAt_metric a h τ)
    · have he : τ = H.time (H.activeStage a) :=
        le_antisymm (hτ.2.trans (not_lt.mp h)) hτ.1
      subst τ
      exact heq_of_eq (H.stageMetric_initial _).symm

theorem activeStage_mem (t : Icc (0 : ℝ) H.horizon) :
    t.1 ∈ H.stageDomain (H.activeStage t) := by
  have hleft := H.activeStage_time_le t
  generalize he : H.activeStage t = k at hleft ⊢
  cases k using Fin.lastCases with
  | last =>
    simpa only [stageDomain, Fin.lastCases_last, Set.mem_Icc] using And.intro hleft t.2.2
  | cast i =>
    simp only [stageDomain, Fin.lastCases_castSucc, Set.mem_Ico]
    change H.time i.castSucc ≤ t.1 ∧ t.1 < H.time i.succ
    refine ⟨hleft, ?_⟩
    have hk : (H.activeStage t).val < H.eventCount := by rw [he]; exact i.isLt
    have hn := H.activeStage_before_next t hk
    have hi : (⟨(H.activeStage t).val + 1, by omega⟩ : Fin (H.eventCount + 1)) = i.succ := by
      apply Fin.ext
      change (H.activeStage t).val + 1 = i.val + 1
      have hv := congrArg Fin.val he
      exact congrArg (· + 1) hv
    simpa only [hi] using hn

theorem restrict_sliceMetric (a : Icc (0 : ℝ) H.horizon)
    (t : Icc (0 : ℝ) (H.restrict a).horizon) :
    HEq ((H.restrict a).stageMetric ((H.restrict a).activeStage t) t.1)
      (H.stageMetric (H.activeStage ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩) t.1) := by
  have he := H.restrict_activeStage a t
  have hm := H.restrict_stageMetric a ((H.restrict a).activeStage t) t.1
    ((H.restrict a).activeStage_mem t)
  rw [he] at hm
  exact hm

theorem exists_time_mem_Ioo_ne_event_times
    {a b : ℝ} (hab : a < b) :
    ∃ τ ∈ Ioo a b, ∀ j : Fin (H.eventCount + 1), τ ≠ H.time j := by
  obtain ⟨τ, hτ, hnot⟩ := (Ioo_infinite hab).exists_notMem_finite (Set.finite_range H.time)
  exact ⟨τ, hτ, fun j hj => hnot ⟨j, hj.symm⟩⟩

theorem mem_event_slab_or_after_stage_of_ne_time
    (first last : Fin (H.eventCount + 1))
    {τ s : ℝ} (hτ : τ ∈ Ioo (H.time first) s)
    (hne : ∀ j : Fin (H.eventCount + 1), τ ≠ H.time j) :
    (∃ next : Fin H.eventCount, first ≤ next.castSucc ∧ next.succ ≤ last ∧
      τ ∈ Ioo (H.time next.castSucc) (H.time next.succ)) ∨
      τ ∈ Ioo (H.time last) s := by
  by_cases hlast : H.time last < τ
  · exact Or.inr ⟨hlast, hτ.2⟩
  have hbefore : τ < H.time last := lt_of_le_of_ne (le_of_not_gt hlast) (hne last)
  let t : Icc (0 : ℝ) H.horizon :=
    ⟨τ, (H.time_nonneg first).trans hτ.1.le,
      hbefore.le.trans (H.time_le_horizon_at last)⟩
  have hk : H.activeStage t < last :=
    H.time_strictMono.lt_iff_lt.mp ((H.activeStage_time_le t).trans_lt hbefore)
  have hkval : (H.activeStage t).val < H.eventCount := by
    have := last.isLt
    have : (H.activeStage t).val < last.val := hk
    omega
  let next : Fin H.eventCount := ⟨(H.activeStage t).val, hkval⟩
  refine Or.inl ⟨next, H.le_activeStage t first hτ.1.le, ?_, ?_, ?_⟩
  · change (H.activeStage t).val + 1 ≤ last.val
    exact hk
  · exact lt_of_le_of_ne (H.activeStage_time_le t) (Ne.symm (hne (H.activeStage t)))
  · exact H.activeStage_before_next t hkval

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_uniform_stage_window_protection (K : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
        (p : (H.stageAt t).Carrier) (r : ℝ), 0 < r →
        τ * r ^ 2 ≤ (t : ℝ) - H.time (H.activeStage t) →
        (∀ s ∈ Icc ((t : ℝ) - τ * r ^ 2) t.val,
          ∀ x ∈ riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (3 * r),
            normSq0S (H.stageMetric (H.activeStage t) s) x 4
              (metricRm04At (H.stageMetric (H.activeStage t) s) x) ≤ K / r ^ 4) →
        ∀ s ∈ Icc ((t : ℝ) - τ * r ^ 2) t.val,
          s ∈ H.stageDomain (H.activeStage t) ∧
          riemannianClosedBallOf (H.stageMetric (H.activeStage t) s) p (2 * r) ⊆
            riemannianBallOf (H.stageMetric (H.activeStage t) t) p (3 * r) ∧
          IsCompact (riemannianClosedBallOf
            (H.stageMetric (H.activeStage t) s) p (2 * r)) := by
  obtain ⟨τ, hτ, hτbound⟩ :=
    DifferentialGeometry.RicciFlow.exists_uniform_backward_ball_capture K
  refine ⟨τ, hτ, ?_⟩
  intro H t p r hr hage hRm s hs
  let k := H.activeStage t
  let birth : ℝ := H.time k
  have hδ : 0 < τ * r ^ 2 := mul_pos hτ (sq_pos_of_pos hr)
  have hbirth : birth < (t : ℝ) := by linarith [hage, hδ]
  let S := (H.closedPrefixAt t hbirth).flow
  have hS : IsSolutionOn S _ := (H.closedPrefixAt t hbirth).equation
  have hmetric (v : ℝ) : S.metric v = H.stageMetric k v :=
    H.closedPrefixAt_metric t hbirth v
  have hRm' : ∀ u ∈ Icc ((t : ℝ) - τ * r ^ 2) t.val,
      ∀ x ∈ riemannianClosedBallOf (S.metric t) p (3 * r),
        normSq0S (S.metric u) x 4 (metricRm04At (S.metric u) x) ≤ K / r ^ 4 := by
    intro u hu x hx
    rw [hmetric t] at hx
    rw [hmetric u]
    exact hRm u hu x hx
  obtain ⟨hball, hcpt⟩ := hτbound (a := birth) (t := (t : ℝ)) hbirth S hS p r hr hage hRm' s hs
  have hbs : birth ≤ s := by linarith [hage, hs.1, hδ]
  let v : Icc (0 : ℝ) H.horizon :=
    ⟨s, (H.time_nonneg k).trans hbs, hs.2.trans t.property.2⟩
  have hstage : H.activeStage v = k := le_antisymm
    (H.activeStage_mono (show v ≤ t from hs.2)) (H.le_activeStage v k hbs)
  have hdom : s ∈ H.stageDomain k := by
    have hh := H.activeStage_mem v
    simpa only [hstage] using hh
  refine ⟨hdom, ?_, ?_⟩
  · simpa only [hmetric s, hmetric t] using hball
  · simpa only [hmetric s] using hcpt

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
