module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AmbientIsotopyExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspExteriorRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageLift
import all Mathlib.Geometry.Manifold.LocalDiffeomorph


@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology




open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open Set
open scoped Manifold ContDiff




open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem postStage_eq_observe_stage_last (O : ObservationTower P g) {t : ℝ} (ht : 0 ≤ t) :
    postStage O t = (O.observe t ht).stage (Fin.last (O.observe t ht).eventCount) := by
  have hobs : O.observe (max t 0) (le_max_right t 0) = O.observe t ht := by
    have hsub : (⟨max t 0, le_max_right t 0⟩ : {t : ℝ // 0 ≤ t}) = ⟨t, ht⟩ :=
      Subtype.ext (max_eq_left ht)
    exact congrArg (fun t : {t : ℝ // 0 ≤ t} => O.observe t.val t.property) hsub
  exact congrArg (fun H : EventData.ObservedHistory => H.stage (Fin.last H.eventCount)) hobs

def timeIn (O : ObservationTower P g) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (htn : t ≤ n) :
    Icc (0 : ℝ) (O.history n).horizon :=
  ⟨t, ht, by rw [O.horizon_eq]; exact htn⟩

theorem postStage_eq_history (O : ObservationTower P g) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (htn : t ≤ n) :
    postStage O t =
      (O.history n).stage ((O.history n).activeStage (timeIn O n ht htn)) := by
  rw [postStage_eq_observe_stage_last O ht]
  have R := O.observe_eq_atIndex n t ht htn
  have hj : Fin.cast (congrArg (· + 1) R.count_eq) (Fin.last (O.observe t ht).eventCount) =
      Fin.last (O.atIndex n t ht htn).eventCount := Fin.ext R.count_eq
  rw [R.stage_eq (Fin.last (O.observe t ht).eventCount), hj]
  rfl

theorem restrict_stageMetric_last_heq (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (hlt : H.time (H.activeStage t) < t.1) :
    HEq ((H.restrict t).stageMetric (Fin.last (H.restrict t).eventCount) t.1)
      (H.stageMetric (H.activeStage t) t.1) := by
  have hf : (H.restrict t).time (Fin.last (H.restrict t).eventCount) <
      (H.restrict t).horizon := hlt
  simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left hf]
  exact heq_of_eq (H.closedPrefixAt_metric t hlt t.1)

theorem postMetric_heq_observe (O : ObservationTower P g) {t : ℝ} (ht : 0 ≤ t) :
    HEq (postMetric O t)
      ((O.observe t ht).stageMetric (Fin.last (O.observe t ht).eventCount) t) := by
  have htime : max t 0 = t := max_eq_left ht
  have hobs : O.observe (max t 0) (le_max_right t 0) = O.observe t ht := by
    have hsub : (⟨max t 0, le_max_right t 0⟩ : {t : ℝ // 0 ≤ t}) = ⟨t, ht⟩ :=
      Subtype.ext htime
    exact congrArg (fun t : {t : ℝ // 0 ≤ t} => O.observe t.val t.property) hsub
  have hmetric : ∀ {H H' : EventData.ObservedHistory}, H = H' → ∀ t : ℝ,
      HEq (H.stageMetric (Fin.last H.eventCount) t)
        (H'.stageMetric (Fin.last H'.eventCount) t) := by
    intro H H' h t
    cases h
    rfl
  exact (heq_of_eq (congrArg
    (fun τ => (O.observe (max t 0) (le_max_right t 0)).stageMetric
      (Fin.last (O.observe (max t 0) (le_max_right t 0)).eventCount) τ) htime)).trans
    (hmetric hobs t)

theorem postMetric_heq_history (O : ObservationTower P g) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (htn : t ≤ n)
    (hlt : (O.history n).time ((O.history n).activeStage (timeIn O n ht htn)) < t) :
    HEq (postMetric O t)
      ((O.history n).stageMetric ((O.history n).activeStage (timeIn O n ht htn)) t) := by
  refine (postMetric_heq_observe O ht).trans ?_
  have R := O.observe_eq_atIndex n t ht htn
  have hj : Fin.cast (congrArg (· + 1) R.count_eq) (Fin.last (O.observe t ht).eventCount) =
      Fin.last (O.atIndex n t ht htn).eventCount := Fin.ext R.count_eq
  have hdom : t ∈ (O.observe t ht).stageDomain (Fin.last (O.observe t ht).eventCount) := by
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last]
    exact ⟨(O.observe t ht).time_le_horizon, le_rfl⟩
  refine (R.metric_heq _ t hdom).trans ?_
  rw [hj]
  exact restrict_stageMetric_last_heq (O.history n) (timeIn O n ht htn) hlt

theorem time_le_of_no_event (O : ObservationTower P g) (n : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t t' : ℝ} (ht : t ∈ Ioo a b)
    (ht' : t' ∈ Ioo a b) (j : Fin ((O.history n).eventCount + 1))
    (hj : (O.history n).time j ≤ t') : (O.history n).time j ≤ t := by
  by_contra hlt
  rw [not_le] at hlt
  cases j using Fin.cases with
  | zero =>
    rw [(O.history n).time_zero] at hlt
    exact absurd (ha.trans_lt ht.1) (not_lt.mpr hlt.le)
  | succ i =>
    have hmem : (O.history n).time i.succ ∈ O.eventTimes :=
      Set.mem_iUnion.2 ⟨n, i, rfl⟩
    exact hno _ hmem ⟨ht.1.trans hlt, hj.trans_lt ht'.2⟩

theorem activeStage_eq_of_no_event_timeIn (O : ObservationTower P g) (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t t' : ℝ}
    (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) (htt : t ≤ t') (ht0 : 0 ≤ t) (ht'0 : 0 ≤ t')
    (htn : t ≤ n) (ht'n : t' ≤ n) :
    (O.history n).activeStage (timeIn O n ht0 htn) =
      (O.history n).activeStage (timeIn O n ht'0 ht'n) := by
  refine le_antisymm ((O.history n).activeStage_mono htt) ?_
  exact (O.history n).le_activeStage _ _
    (time_le_of_no_event O n ha hno ht ht' _ ((O.history n).activeStage_time_le _))

theorem time_activeStage_lt (O : ObservationTower P g) (n : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t : ℝ} (ht : t ∈ Ioo a b) (ht0 : 0 ≤ t)
    (htn : t ≤ n) :
    (O.history n).time ((O.history n).activeStage (timeIn O n ht0 htn)) < t := by
  refine lt_of_le_of_ne ((O.history n).activeStage_time_le _) ?_
  intro heq
  generalize hj : (O.history n).activeStage (timeIn O n ht0 htn) = j at heq
  cases j using Fin.cases with
  | zero =>
    rw [(O.history n).time_zero] at heq
    exact absurd (ha.trans_lt ht.1) (by rw [← heq]; exact lt_irrefl _)
  | succ i =>
    have hmem : (O.history n).time i.succ ∈ O.eventTimes :=
      Set.mem_iUnion.2 ⟨n, i, rfl⟩
    exact hno _ hmem (by rw [heq]; exact ht)

theorem postStage_eq_of_no_event (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t t' : ℝ} (ht : t ∈ Ioo a b)
    (ht' : t' ∈ Ioo a b) : postStage O t = postStage O t' := by
  have key : ∀ {t t' : ℝ}, t ∈ Ioo a b → t' ∈ Ioo a b → t ≤ t' →
      postStage O t = postStage O t' := by
    intro t t' ht ht' htt
    have ht0 : 0 ≤ t := ha.trans ht.1.le
    have ht'0 : 0 ≤ t' := ha.trans ht'.1.le
    have htn : t ≤ (⌈b⌉₊ : ℕ) := ht.2.le.trans (Nat.le_ceil b)
    have ht'n : t' ≤ (⌈b⌉₊ : ℕ) := ht'.2.le.trans (Nat.le_ceil b)
    rw [postStage_eq_history O ⌈b⌉₊ ht0 htn, postStage_eq_history O ⌈b⌉₊ ht'0 ht'n,
      activeStage_eq_of_no_event_timeIn O ⌈b⌉₊ ha hno ht ht' htt ht0 ht'0 htn ht'n]
  rcases le_total t t' with h | h
  · exact key ht ht' h
  · exact (key ht' ht h).symm

def stageDiffeo {S S' : EventData.OrientedThreeStage.{u}} (h : S = S') :
    S.Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ S'.Carrier := by
  subst h
  exact Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.Carrier ∞

theorem heq_stageDiffeo_apply {S S' : EventData.OrientedThreeStage.{u}} (h : S = S')
    (x : S.Carrier) : HEq (stageDiffeo h x) x := by
  subst h
  exact HEq.rfl

def postStageEquiv (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t t' : ℝ} (ht : t ∈ Ioo a b)
    (ht' : t' ∈ Ioo a b) :
    (postStage O t).Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ (postStage O t').Carrier :=
  stageDiffeo (postStage_eq_of_no_event O ha hno ht ht')

open Classical in
def postMetricAt (O : ObservationTower P g) (t₀ t : ℝ) : (postStage O t₀).Metric :=
  if h : postStage O t₀ = postStage O t then
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (postMetric O t) (stageDiffeo h)
  else postMetric O t₀

theorem heq_pullbackMetric_stageDiffeo {S S' : EventData.OrientedThreeStage.{u}} (h : S = S')
    (m : S'.Metric) : HEq (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric m (stageDiffeo h)) m := by
  subst h
  exact heq_of_eq (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl m)

theorem postMetricAt_of_eq (O : ObservationTower P g) {t₀ t : ℝ}
    (h : postStage O t₀ = postStage O t) :
    postMetricAt O t₀ t = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (postMetric O t) (stageDiffeo h) := by
  simp only [postMetricAt, dite_eq_left h]

theorem postMetricAt_self (O : ObservationTower P g) (t₀ : ℝ) :
    postMetricAt O t₀ t₀ = postMetric O t₀ := by
  rw [postMetricAt_of_eq O rfl]
  exact DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl _

theorem heq_postMetricAt (O : ObservationTower P g) {t₀ t : ℝ}
    (h : postStage O t₀ = postStage O t) :
    HEq (postMetricAt O t₀ t) (postMetric O t) := by
  rw [postMetricAt_of_eq O h]
  exact heq_pullbackMetric_stageDiffeo h _

def staticIdx (O : ObservationTower P g) (b : ℝ) {t₀ : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀b : t₀ ≤ b) :
    Fin ((O.history ⌈b⌉₊).eventCount + 1) :=
  (O.history ⌈b⌉₊).activeStage (timeIn O ⌈b⌉₊ ht₀0 (ht₀b.trans (Nat.le_ceil b)))

theorem activeStage_eq_staticIdx (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (ht : t ∈ Ioo a b) :
    (O.history ⌈b⌉₊).activeStage
        (timeIn O ⌈b⌉₊ (ha.trans ht.1.le) (ht.2.le.trans (Nat.le_ceil b))) =
      staticIdx O b (ha.trans ht₀.1.le) ht₀.2.le := by
  rcases le_total t t₀ with h | h
  · exact activeStage_eq_of_no_event_timeIn O ⌈b⌉₊ ha hno ht ht₀ h _ _ _ _
  · exact (activeStage_eq_of_no_event_timeIn O ⌈b⌉₊ ha hno ht₀ ht h _ _ _ _).symm

theorem postStage_eq_static (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (ht : t ∈ Ioo a b) :
    postStage O t =
      (O.history ⌈b⌉₊).stage (staticIdx O b (ha.trans ht₀.1.le) ht₀.2.le) := by
  rw [postStage_eq_history O ⌈b⌉₊ (ha.trans ht.1.le) (ht.2.le.trans (Nat.le_ceil b)),
    activeStage_eq_staticIdx O ha hno ht₀ ht]

theorem postMetric_heq_static (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (ht : t ∈ Ioo a b) :
    HEq (postMetric O t)
      ((O.history ⌈b⌉₊).stageMetric (staticIdx O b (ha.trans ht₀.1.le) ht₀.2.le) t) := by
  have h := postMetric_heq_history O ⌈b⌉₊ (ha.trans ht.1.le)
    (ht.2.le.trans (Nat.le_ceil b)) (time_activeStage_lt O ⌈b⌉₊ ha hno ht _ _)
  rw [activeStage_eq_staticIdx O ha hno ht₀ ht] at h
  exact h

theorem time_staticIdx_lt (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (ht : t ∈ Ioo a b) :
    (O.history ⌈b⌉₊).time (staticIdx O b (ha.trans ht₀.1.le) ht₀.2.le) < t := by
  have h := time_activeStage_lt O ⌈b⌉₊ ha hno ht (ha.trans ht.1.le)
    (ht.2.le.trans (Nat.le_ceil b))
  rw [activeStage_eq_staticIdx O ha hno ht₀ ht] at h
  exact h

theorem lt_time_succ_staticIdx (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (ht : t ∈ Ioo a b) (i : Fin (O.history ⌈b⌉₊).eventCount)
    (hi : staticIdx O b (ha.trans ht₀.1.le) ht₀.2.le = i.castSucc) :
    t < (O.history ⌈b⌉₊).time i.succ := by
  by_contra hle
  rw [not_lt] at hle
  have h := (O.history ⌈b⌉₊).le_activeStage
    (timeIn O ⌈b⌉₊ (ha.trans ht.1.le) (ht.2.le.trans (Nat.le_ceil b))) i.succ hle
  rw [activeStage_eq_staticIdx O ha hno ht₀ ht, hi] at h
  exact absurd h (not_le.mpr (Fin.castSucc_lt_succ (i := i)))

theorem lt_horizon_staticIdx (O : ObservationTower P g) {b t : ℝ} (ht : t < b) :
    t < (O.history ⌈b⌉₊).horizon := by
  rw [O.horizon_eq]
  exact ht.trans_le (Nat.le_ceil b)

theorem exists_stage_flow (H : EventData.ObservedHistory.{u}) (j : Fin (H.eventCount + 1))
    (J : Set ℝ) (s₀ : ℝ) (hs₀ : s₀ ∈ J)
    (hJ : ∀ s ∈ J, H.time j < s ∧ (∀ i : Fin H.eventCount, j = i.castSucc → s < H.time i.succ) ∧
      (j = Fin.last H.eventCount → s < H.horizon)) :
    ∃ (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage j).Carrier)),
      IsSolutionOn S D ∧ (H.stage j).MetricSmoothUpTo S.metric D.carrier ∧ J ⊆ D.regular ∧
        ∀ s ∈ J, S.metric s = H.stageMetric j s := by
  cases j using Fin.lastCases with
  | last =>
    have h : H.time (Fin.last H.eventCount) < H.horizon :=
      (hJ s₀ hs₀).1.trans ((hJ s₀ hs₀).2.2 rfl)
    refine ⟨Analysis.TimeInterval.RealTimeInterval.closed _ _ h.le, (H.finalSlab h).flow, (H.finalSlab h).equation,
      (H.finalSlab h).smoothUpTo, ?_, ?_⟩
    · intro s hs
      exact ⟨(hJ s hs).1, (hJ s hs).2.2 rfl⟩
    · intro s _
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left h]
  | cast i =>
    refine ⟨Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ (H.time_strictMono (Fin.castSucc_lt_succ (i := i))),
      (H.event i).incoming.flow, (H.event i).incoming.equation, (H.event i).incoming.smoothUpTo,
      ?_, ?_⟩
    · intro s hs
      exact ⟨(hJ s hs).1, (hJ s hs).2.1 i rfl⟩
    · intro s _
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]

theorem exists_flow_transfer {Q Q' : EventData.OrientedThreeStage.{u}} (e : Q = Q') (J : Set ℝ)
    (m : ℝ → Q.Metric) (m' : ℝ → Q'.Metric) (hm : ∀ s ∈ J, HEq (m s) (m' s)) :
    (∃ (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := Q'.Carrier)),
      IsSolutionOn S D ∧ Q'.MetricSmoothUpTo S.metric D.carrier ∧ J ⊆ D.regular ∧
        ∀ s ∈ J, S.metric s = m' s) →
    (∃ (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := Q.Carrier)),
      IsSolutionOn S D ∧ Q.MetricSmoothUpTo S.metric D.carrier ∧ J ⊆ D.regular ∧
        ∀ s ∈ J, S.metric s = m s) := by
  subst e
  rintro ⟨D, S, hS, hsm, hreg, hmeq⟩
  exact ⟨D, S, hS, hsm, hreg, fun s hs => (hmeq s hs).trans (eq_of_heq (hm s hs)).symm⟩

theorem exists_stageFlow_of_no_event (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) :
    ∃ (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (postStage O t₀).Carrier)),
      IsSolutionOn S D ∧ (postStage O t₀).MetricSmoothUpTo S.metric D.carrier ∧
        Ioo a b ⊆ D.regular ∧ ∀ s ∈ Ioo a b, S.metric s = postMetricAt O t₀ s := by
  refine exists_flow_transfer (postStage_eq_static O ha hno ht₀ ht₀) (Ioo a b)
    (postMetricAt O t₀) (fun s => (O.history ⌈b⌉₊).stageMetric
      (staticIdx O b (ha.trans ht₀.1.le) ht₀.2.le) s) ?_ ?_
  · intro s hs
    exact (heq_postMetricAt O (postStage_eq_of_no_event O ha hno ht₀ hs)).trans
      (postMetric_heq_static O ha hno ht₀ hs)
  · refine exists_stage_flow (O.history ⌈b⌉₊) _ (Ioo a b) t₀ ht₀ ?_
    intro s hs
    refine ⟨time_staticIdx_lt O ha hno ht₀ hs, ?_, ?_⟩
    · intro i hi
      exact lt_time_succ_staticIdx O ha hno ht₀ hs i hi
    · intro _
      exact lt_horizon_staticIdx O hs.2

theorem exists_noEvent_interval (O : ObservationTower P g) {τ : ℝ} (hτ : 0 < τ)
    (hreg : τ ∉ O.eventTimes) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ ∀ s ∈ O.eventTimes, s ∉ Ioo a b := by
  have hfin : (O.eventTimes ∩ Icc 0 (τ + 1)).Finite := O.eventTimes_finite_Icc 0 (τ + 1)
  have hτ' : τ ∈ (O.eventTimes ∩ Icc 0 (τ + 1))ᶜ := fun h => hreg h.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl τ hτ'
  refine ⟨τ - min ε τ, τ + min ε 1, ?_, ?_, ?_, ?_⟩
  · linarith [min_le_right ε τ]
  · linarith [lt_min hε hτ]
  · linarith [lt_min hε one_pos]
  · intro s hs hI
    have hd : dist s τ < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hI.1, hI.2, min_le_left ε τ, min_le_left ε 1]
    refine hball hd ⟨hs, ?_, ?_⟩
    · linarith [hI.1, min_le_right ε τ]
    · linarith [hI.2, min_le_right ε 1]

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem restrict_stageMetric_last_heq_gen (H : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) :
    HEq ((H.restrict t).stageMetric (Fin.last (H.restrict t).eventCount) t.1)
      (H.stageMetric (H.activeStage t) t.1) := by
  by_cases hlt : H.time (H.activeStage t) < t.1
  · exact restrict_stageMetric_last_heq H t hlt
  · have heq : H.time (H.activeStage t) = t.1 :=
      le_antisymm (H.activeStage_time_le t) (not_lt.mp hlt)
    have hf : ¬ (H.restrict t).time (Fin.last (H.restrict t).eventCount) <
        (H.restrict t).horizon := hlt
    have key : H.stageMetric (H.activeStage t) t.1 = H.initialMetric (H.activeStage t) := by
      rw [← heq]
      exact EventData.ObservedHistory.stageMetric_initial H _
    rw [key]
    simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, hf, dite_false]
    exact HEq.rfl

theorem postMetric_heq_history_gen (O : ObservationTower P g) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (htn : t ≤ n) :
    HEq (postMetric O t)
      ((O.history n).stageMetric ((O.history n).activeStage (timeIn O n ht htn)) t) := by
  refine (postMetric_heq_observe O ht).trans ?_
  have R := O.observe_eq_atIndex n t ht htn
  have hj : Fin.cast (congrArg (· + 1) R.count_eq) (Fin.last (O.observe t ht).eventCount) =
      Fin.last (O.atIndex n t ht htn).eventCount := Fin.ext R.count_eq
  have hdom : t ∈ (O.observe t ht).stageDomain (Fin.last (O.observe t ht).eventCount) := by
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last]
    exact ⟨(O.observe t ht).time_le_horizon, le_rfl⟩
  refine (R.metric_heq _ t hdom).trans ?_
  rw [hj]
  exact restrict_stageMetric_last_heq_gen (O.history n) (timeIn O n ht htn)

theorem postStage_eq_activeStage (O : ObservationTower P g) (n : ℕ)
    (t : Icc (0 : ℝ) (O.history n).horizon) :
    postStage O t.1 = (O.history n).stageAt t := by
  have htn : t.1 ≤ n := t.2.2.trans (O.horizon_eq n).le
  exact postStage_eq_history O n t.2.1 htn

theorem postStage_eq_stageAt_tower (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ)
    (t : Icc (0 : ℝ) (F.tower.history n).horizon) :
    postStage F.observation t.1 = (F.tower.history n).toHistory.stageAt t :=
  postStage_eq_activeStage F.observation n t

theorem postMetric_heq_stageMetric_tower (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ)
    (t : Icc (0 : ℝ) (F.tower.history n).horizon) :
    HEq (postMetric F.observation t.1)
      ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage t) t.1) :=
  DifferentialGeometry.RicciFlow.LongTime.postMetric_heq_stageMetric F.observation n t

theorem inner_eq_of_heq {S S' : EventData.OrientedThreeStage.{u}} (h : S = S') {m : S.Metric}
    {m' : S'.Metric} (hm : HEq m m') (x : S.Carrier) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    m.inner x v w = m'.inner (cast (congrArg EventData.OrientedThreeStage.Carrier h) x) v w := by
  subst h
  rw [eq_of_heq hm]
  rfl

theorem postMetric_inner_eq_stageMetric (O : ObservationTower P g) (n : ℕ)
    (t : Icc (0 : ℝ) (O.history n).horizon) (x : (postStage O t.1).Carrier)
    (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    (postMetric O t.1).inner x v w =
      ((O.history n).stageMetric ((O.history n).activeStage t) t.1).inner
        (cast (congrArg EventData.OrientedThreeStage.Carrier (postStage_eq_activeStage O n t)) x) v w :=
  inner_eq_of_heq (postStage_eq_activeStage O n t) (DifferentialGeometry.RicciFlow.LongTime.postMetric_heq_stageMetric O n t)
    x v w

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem survivorMap_heq_of_eq (H : EventData.ObservedHistory.{u}) (first last : Fin (H.eventCount + 1))
    (hle : first ≤ last) {j j' : Fin (H.eventCount + 1)} (hj : j = j') (h1 : first ≤ j)
    (h2 : j ≤ last) (h1' : first ≤ j') (h2' : j' ≤ last)
    (w : H.backwardSurvivorDomain first last hle) :
    HEq (H.backwardSurvivorMap first last hle j h1 h2 w)
      (H.backwardSurvivorMap first last hle j' h1' h2' w) := by
  subst hj
  rfl

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem stageDiffeo_windowEmbed (T : ObservationTower P g) (N : ℕ)
    (Fs Ls : Fin ((T.history N).eventCount + 1)) (hFL : Fs ≤ Ls) (J : Set ℝ)
    (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (T.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (T.history N).horizon), t ∈ J →
      Fs ≤ (T.history N).activeStage ⟨t, h0, h1⟩ ∧ (T.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)
    {t t' : ℝ} (ht : t ∈ J) (ht' : t' ∈ J)
    (hact : (T.history N).activeStage ⟨t, (hJh t ht).1, (hJh t ht).2⟩ =
      (T.history N).activeStage ⟨t', (hJh t' ht').1, (hJh t' ht').2⟩)
    (h : postStage T t' = postStage T t) (w : (T.history N).backwardSurvivorDomain Fs Ls hFL) :
    stageDiffeo h (windowEmbed T N Fs Ls hFL J hJh hst t' ht' w) =
      windowEmbed T N Fs Ls hFL J hJh hst t ht w := by
  apply eq_of_heq
  refine (heq_stageDiffeo_apply h _).trans ?_
  refine (carrierHomeo_heq _ _).trans ?_
  refine HEq.trans ?_ (carrierHomeo_heq _ _).symm
  exact survivorMap_heq_of_eq _ _ _ _ hact.symm _ _ _ _ w

theorem activeStage_eq_any (O : ObservationTower P g) (n : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t t' : ℝ} (ht : t ∈ Ioo a b)
    (ht' : t' ∈ Ioo a b) (ht0 : 0 ≤ t) (ht'0 : 0 ≤ t') (htn : t ≤ n) (ht'n : t' ≤ n) :
    (O.history n).activeStage (timeIn O n ht0 htn) =
      (O.history n).activeStage (timeIn O n ht'0 ht'n) := by
  rcases le_total t t' with h | h
  · exact activeStage_eq_of_no_event_timeIn O n ha hno ht ht' h ht0 ht'0 htn ht'n
  · exact (activeStage_eq_of_no_event_timeIn O n ha hno ht' ht h ht'0 ht0 ht'n htn).symm

section Main

variable {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}

theorem window_data_of_no_event (cores : PersistentHyperbolicCores F K)
    (E : PersistentCuspExterior cores) (i₀ : Fin cores.count)
    (port : Fin (E.truncation i₀).count) (loop : freeLoop Torus)
    (γ : (t : ℝ) → E.start ≤ t → freeLoop (postStage F.observation t).Carrier)
    (hγ : ∀ t (ht : E.start ≤ t) x, γ t ht x = cores.map i₀ t (E.after_cores.trans ht)
      ((E.truncation i₀).cuspMap port (loop x, halfZero)))
    {t₀ : ℝ} (ht₀ : E.start < t₀) (hreg : t₀ ∉ F.observation.eventTimes) :
    ∃ (I : Set ℝ) (D : Analysis.TimeInterval.RealTimeInterval)
      (G : ℝ → SmoothRiemannianMetric (𝓡 3) (postStage F.observation t₀).Carrier)
      (Φ : ℝ → (postStage F.observation t₀).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        (postStage F.observation t₀).Carrier),
      IsOpen I ∧ t₀ ∈ I ∧ DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D G ∧ D.regular ∈ 𝓝 t₀ ∧
      G t₀ = postMetric F.observation t₀ ∧
      (∀ t ∈ I, ∀ (x : (postStage F.observation t₀).Carrier) (A B : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        HasDerivAt (fun r : ℝ => (G r).inner x A B)
          (-2 * ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (G t) x A B) t) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × (postStage F.observation t₀).Carrier => Φ p.1 p.2) (I ×ˢ univ) ∧
      Φ t₀ = Diffeomorph.refl (𝓡 3) (postStage F.observation t₀).Carrier ∞ ∧
      ∀ t ∈ I, ∀ ht : E.start ≤ t,
        ∃ ι : (postStage F.observation t₀).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (postStage F.observation t).Carrier,
          G t = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (postMetric F.observation t) ι ∧
          (∀ θ, ι (Φ t (γ t₀ ht₀.le θ)) = γ t ht θ) ∧
          (fun p => ι (Φ t p)) '' E.region t₀ = E.region t := by
  classical
  have hcs : cores.start < t₀ := lt_of_le_of_lt E.after_cores ht₀
  have ht0pos : 0 < t₀ := cores.start_pos.trans hcs
  obtain ⟨a0, b0, ha0, ha0t, htb0, hno⟩ :=
    exists_noEvent_interval F.observation ht0pos hreg
  obtain ⟨Dt, S, hS, hsm, hDreg, hmeq⟩ :=
    exists_stageFlow_of_no_event F.observation ha0 hno (t₀ := t₀) ⟨ha0t, htb0⟩
  have hSc : ∀ i, IsCompact (range (E.truncation i).inclusion) := fun i =>
    isCompact_range (E.truncation i).inclusion.continuous
  have hdom : ∀ i, range (E.truncation i).inclusion ⊆ cores.domain i t₀ := fun i =>
    E.truncation_range_subset_domain i ht₀.le
  obtain ⟨N, Fs, Ls, hFL, J, U, z, hJh, hst, hτJ, hJo, -, hJstart, hUo, hSU, hUd, hz, hemb, hag,
      -⟩ :=
    exists_static_identification cores hcs (fun i => range (E.truncation i).inclusion) hSc hdom
  have hJ' : IsOpen (J ∩ Ioi E.start ∩ Ioo a0 b0) := (hJo.inter isOpen_Ioi).inter isOpen_Ioo
  obtain ⟨l, u, ⟨hl, hu⟩, hIoo⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hJ'.mem_nhds ⟨⟨hτJ, ht₀⟩, ha0t, htb0⟩)
  obtain ⟨a, b, hτab, hIcc⟩ : ∃ a b : ℝ, (a < t₀ ∧ t₀ < b) ∧
      Icc a b ⊆ J ∩ Ioi E.start ∩ Ioo a0 b0 :=
    ⟨(l + t₀) / 2, (t₀ + u) / 2, ⟨by linarith, by linarith⟩,
      fun t ht => hIoo ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hJab : Icc a b ⊆ J := fun t ht => (hIcc ht).1.1
  have hEab : ∀ t ∈ Icc a b, E.start ≤ t := fun t ht => (hIcc ht).1.2.le
  have hIno : ∀ t ∈ Icc a b, t ∈ Ioo a0 b0 := fun t ht => (hIcc ht).2
  obtain ⟨Φd, C, hCc, hsmd, hself, hcoc, hsupp, hmap⟩ := exists_window_isotopy cores N Fs Ls
    hFL J hJh hst z U (fun i => range (E.truncation i).inclusion) hJo hJstart hUo hSc hSU hUd hz
    hag (a := a) (b := b) (hτab.1.le.trans hτab.2.le) hJab
  have hι₀ld := windowEmbed_isLocalDiffeomorph F.observation N Fs Ls hFL J hJh hst t₀ hτJ
  have hι₀inj := windowEmbed_injective F.observation N Fs Ls hFL J hJh hst t₀ hτJ
  have : Nonempty ((F.observation.history N).backwardSurvivorDomain Fs Ls hFL) :=
    ⟨z i₀ (t₀, (cores.model i₀).basepoint)⟩
  have hsmX := contMDiff_isotopyExtend (hemb t₀ hτJ).1 hι₀ld hsmd hCc hsupp
  refine ⟨Ioo a b, Dt, S.metric, fun t => isotopyDiffeo hι₀inj hself hcoc hsmX t₀ t,
    isOpen_Ioo, hτab, hS.smoothMetric,
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨ha0t, htb0⟩) hDreg,
    (hmeq t₀ ⟨ha0t, htb0⟩).trans (postMetricAt_self _ _), ?_, ?_, ?_, ?_⟩
  · intro t ht x A B
    have hts : t ∈ Ioo a0 b0 := hIno t (Ioo_subset_Icc_self ht)
    have hd := (hS.equation ⟨t, hDreg hts⟩ x A B).hasDerivAt (Dt.regular_mem_nhds (hDreg hts))
    have hric : DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) S.ricciAt t x A B =
        ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.metric t) x A B :=
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) _ x A B
    rw [hric] at hd
    exact hd
  · refine ContMDiff.contMDiffOn ?_
    exact hsmX.comp (f := fun p : ℝ × (postStage F.observation t₀).Carrier => ((t₀, p.1), p.2))
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  · ext x
    exact isotopyExtend_self hι₀inj hself t₀ x
  · intro t ht hE
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have ht₀Icc : t₀ ∈ Icc a b := ⟨hτab.1.le, hτab.2.le⟩
    have htJ : t ∈ J := hJab htIcc
    have hnoI : t ∈ Ioo a0 b0 := hIno t htIcc
    have hp : postStage F.observation t₀ = postStage F.observation t :=
      postStage_eq_of_no_event F.observation ha0 hno ⟨ha0t, htb0⟩ hnoI
    have hact : (F.observation.history N).activeStage ⟨t, (hJh t htJ).1, (hJh t htJ).2⟩ =
        (F.observation.history N).activeStage ⟨t₀, (hJh t₀ hτJ).1, (hJh t₀ hτJ).2⟩ :=
      activeStage_eq_any F.observation N ha0 hno hnoI ⟨ha0t, htb0⟩ (hJh t htJ).1 (hJh t₀ hτJ).1
        ((hJh t htJ).2.trans (F.observation.horizon_eq N).le)
        ((hJh t₀ hτJ).2.trans (F.observation.horizon_eq N).le)
    have hY : ∀ w, stageDiffeo hp (windowEmbed F.observation N Fs Ls hFL J hJh hst t₀ hτJ w) =
        windowEmbed F.observation N Fs Ls hFL J hJh hst t htJ w :=
      stageDiffeo_windowEmbed F.observation N Fs Ls hFL J hJh hst htJ hτJ hact hp
    have hΦ : ∀ i, ∀ x ∈ range (E.truncation i).inclusion,
        Φd t₀ t (z i (t₀, x)) = z i (t, x) := fun i x hx => hmap i t₀ ht₀Icc t htIcc x hx
    have hΦ' : ∀ i, ∀ x ∈ range (E.truncation i).inclusion,
        Φd t t₀ (z i (t, x)) = z i (t₀, x) := fun i x hx => hmap i t htIcc t₀ ht₀Icc x hx
    refine ⟨stageDiffeo hp, ?_, ?_, ?_⟩
    · rw [hmeq t hnoI, postMetricAt_of_eq F.observation hp,
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
    · intro θ
      rw [hγ t₀ ht₀.le θ, hγ t hE θ]
      have hy₀ : (E.truncation i₀).cuspMap port (loop θ, halfZero) ∈
          range (E.truncation i₀).inclusion := by
        rw [(E.truncation i₀).cusp_zero]
        exact ⟨_, rfl⟩
      have h1 := hag i₀ t₀ hτJ (E.after_cores.trans ht₀.le) _ (hSU i₀ hy₀)
      have h2 := hag i₀ t htJ (E.after_cores.trans hE) _ (hSU i₀ hy₀)
      change stageDiffeo hp (isotopyExtend
        (windowEmbed F.observation N Fs Ls hFL J hJh hst t₀ hτJ) Φd t₀ t
        (cores.map i₀ t₀ (E.after_cores.trans ht₀.le) _)) = _
      rw [← h1, isotopyExtend_apply hι₀inj, hΦ i₀ _ hy₀, hY, h2]
    · have hiff : ∀ x, x ∈ E.region t₀ ↔ stageDiffeo hp (isotopyExtend
          (windowEmbed F.observation N Fs Ls hFL J hJh hst t₀ hτJ) Φd t₀ t x) ∈ E.region t := by
        intro x
        constructor
        · intro hx
          by_cases hr : x ∈ range (windowEmbed F.observation N Fs Ls hFL J hJh hst t₀ hτJ)
          · obtain ⟨w, rfl⟩ := hr
            rw [isotopyExtend_apply hι₀inj, hY]
            have hreg_t := windowTransport_region cores N Fs Ls hFL J hJh hst z U
              (fun i => range (E.truncation i).inclusion) hSU hag Φd t₀ t hτJ htJ
              (z i₀ (t₀, (cores.model i₀).basepoint)) E
              (fun _ _ hx => hx) hΦ hΦ' hself hcoc ht₀.le hE
            have hmem : windowTransport F.observation N Fs Ls hFL J hJh hst Φd t₀ t hτJ htJ
                (z i₀ (t₀, (cores.model i₀).basepoint))
                (windowEmbed F.observation N Fs Ls hFL J hJh hst t₀ hτJ w) ∈
                E.region t ∩ range (windowEmbed F.observation N Fs Ls hFL J hJh hst t htJ) := by
              rw [← hreg_t]
              exact ⟨_, ⟨hx, ⟨w, rfl⟩⟩, rfl⟩
            rw [windowTransport_apply] at hmem
            exact hmem.1
          · rw [isotopyExtend_of_not_range _ _ hr, region_eq_compl_cuspPart E hE]
            intro hmem
            obtain ⟨j, y, ⟨c, hc, rfl⟩, hy⟩ := Set.mem_iUnion.1 hmem
            apply hr
            have hz := hag j t htJ (E.after_cores.trans hE) _ (hSU j ⟨c, rfl⟩)
            rw [← hY] at hz
            have h3 : stageDiffeo hp (windowEmbed F.observation N Fs Ls hFL J hJh hst t₀ hτJ
                (z j (t, (E.truncation j).inclusion c))) = stageDiffeo hp x := hz.trans hy
            exact ⟨z j (t, (E.truncation j).inclusion c), (stageDiffeo hp).injective h3⟩
        · intro hx
          by_contra hnot
          rw [region_eq_compl_cuspPart E ht₀.le, Set.mem_compl_iff, not_not] at hnot
          obtain ⟨j, y, ⟨c, hc, rfl⟩, rfl⟩ := Set.mem_iUnion.1 hnot
          have hc0 : (E.truncation j).inclusion c ∈ range (E.truncation j).inclusion := ⟨c, rfl⟩
          have h0 := hag j t₀ hτJ (E.after_cores.trans ht₀.le) _ (hSU j hc0)
          have h1 := hag j t htJ (E.after_cores.trans hE) _ (hSU j hc0)
          rw [← h0, isotopyExtend_apply hι₀inj, hΦ j _ hc0, hY, h1,
            region_eq_compl_cuspPart E hE] at hx
          exact hx (Set.mem_iUnion.2 ⟨j, _, ⟨c, hc, rfl⟩, rfl⟩)
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hiff x).1 hx
      · intro hy
        refine ⟨isotopyExtend (windowEmbed F.observation N Fs Ls hFL J hJh hst t₀ hτJ) Φd
          t t₀ ((stageDiffeo hp).symm y), ?_, ?_⟩
        · rw [hiff]
          rw [isotopyExtend_comp hι₀inj hcoc, isotopyExtend_self hι₀inj hself,
            Diffeomorph.apply_symm_apply]
          exact hy
        · change stageDiffeo hp (isotopyExtend _ Φd t₀ t (isotopyExtend _ Φd t t₀ _)) = y
          rw [isotopyExtend_comp hι₀inj hcoc, isotopyExtend_self hι₀inj hself,
            Diffeomorph.apply_symm_apply]

end Main

section Consumer

open DifferentialGeometry.Geometry

variable {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {cores : PersistentHyperbolicCores F K}

end Consumer

end DifferentialGeometry.RicciFlow.LongTime
