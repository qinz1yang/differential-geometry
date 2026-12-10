module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TubeThread
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem tube_stage (s : RegularSlice F.observation) {j : Fin (sliceHistory F s).eventCount}
    {q : ((sliceHistory F s).toHistory.stage (Fin.last (sliceHistory F s).eventCount)).Carrier}
    (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
      (Fin.last (sliceHistory F s).eventCount) (Fin.le_last _) q) {R Bd : ℝ}
    (htube : ∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
      (hav : towerIdx s j.succ ≤ (sliceTowerHistory s).activeStage v)
      (hvt : (sliceTowerHistory s).activeStage v ≤
        towerIdx s (Fin.last (sliceHistory F s).eventCount)),
      v.val ≤ s.time →
      ∀ q ∈ riemannianBallOf
        ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v)
        ((towerTrace s B).point ((sliceTowerHistory s).activeStage v) hav hvt) R,
      Real.sqrt (normSq0S
        ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q 4
        (metricRm04At
          ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q)) ≤ Bd)
    (t : ℝ) (m : Fin ((sliceHistory F s).eventCount + 1)) (hm : j.succ ≤ m)
    (ht1 : (sliceTowerHistory s).time (towerIdx s m) ≤ t) (ht2 : t ≤ s.time)
    (hmax : ∀ k : Fin ((sliceTowerHistory s).eventCount + 1),
      (sliceTowerHistory s).time k ≤ t → k ≤ towerIdx s m) :
    ∀ x ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric (towerIdx s m) t)
        (B.point m hm (Fin.le_last _)) R,
      Real.sqrt (normSq0S ((sliceTowerHistory s).stageMetric (towerIdx s m) t) x 4
        (metricRm04At ((sliceTowerHistory s).stageMetric (towerIdx s m) t) x)) ≤ Bd := by
  have h0 : 0 ≤ t := ((sliceTowerHistory s).time_nonneg _).trans ht1
  have hh : t ≤ (sliceTowerHistory s).horizon := ht2.trans (sliceTowerTime s).2.2
  let v : Icc (0 : ℝ) (sliceTowerHistory s).horizon := ⟨t, h0, hh⟩
  have hv : (sliceTowerHistory s).activeStage v = towerIdx s m :=
    EventData.ObservedHistory.activeStage_eq_of_maximal _ v _ ht1 hmax
  have key : ∀ (m' : Fin ((sliceTowerHistory s).eventCount + 1))
      (hv' : (sliceTowerHistory s).activeStage v = m')
      (hav' : towerIdx s j.succ ≤ m') (hvt' : m' ≤ towerIdx s (Fin.last (sliceHistory F s).eventCount)),
      ∀ x ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric m' t) ((towerTrace s B).point m' hav' hvt') R,
      Real.sqrt (normSq0S ((sliceTowerHistory s).stageMetric m' t) x 4
        (metricRm04At ((sliceTowerHistory s).stageMetric m' t) x)) ≤ Bd := by
    intro m' hv'
    subst hv'
    intro hav' hvt'
    exact htube v hav' hvt' ht2
  exact key (towerIdx s m) hv ((Fin.castLE_le_castLE_iff _).mpr hm) ((Fin.castLE_le_castLE_iff _).mpr (Fin.le_last _))

private theorem sm_aux_S146 (Ht : EventData.ObservedHistory.{u}) (m : Fin (Ht.eventCount + 1)) (i' : Fin Ht.eventCount)
    (hm : m = i'.castSucc) (t R Bd : ℝ) (u : (Ht.stage m).Carrier)
    (h : ∀ x ∈ riemannianBallOf (Ht.stageMetric m t) u R,
      Real.sqrt (normSq0S (Ht.stageMetric m t) x 4 (metricRm04At (Ht.stageMetric m t) x)) ≤ Bd) :
    ∀ x ∈ riemannianBallOf ((Ht.event i').incoming.flow.metric t) (hm ▸ u) R,
      Real.sqrt (normSq0S ((Ht.event i').incoming.flow.metric t) x 4
        ((Ht.event i').incoming.flow.rm04 t x)) ≤ Bd := by
  subst hm
  have e : Ht.stageMetric i'.castSucc t = (Ht.event i').incoming.flow.metric t := by
    simp [EventData.ObservedHistory.stageMetric]
  rw [e] at h
  intro x hx
  have := h x hx
  rwa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply]

theorem tube_slab (s : RegularSlice F.observation) {j : Fin (sliceHistory F s).eventCount}
    {q : ((sliceHistory F s).toHistory.stage (Fin.last (sliceHistory F s).eventCount)).Carrier}
    (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
      (Fin.last (sliceHistory F s).eventCount) (Fin.le_last _) q) {R Bd : ℝ}
    (htube : ∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
      (hav : towerIdx s j.succ ≤ (sliceTowerHistory s).activeStage v)
      (hvt : (sliceTowerHistory s).activeStage v ≤
        towerIdx s (Fin.last (sliceHistory F s).eventCount)),
      v.val ≤ s.time →
      ∀ q ∈ riemannianBallOf
        ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v)
        ((towerTrace s B).point ((sliceTowerHistory s).activeStage v) hav hvt) R,
      Real.sqrt (normSq0S
        ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q 4
        (metricRm04At
          ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q)) ≤ Bd) :
    ∀ (i : Fin (sliceHistory F s).eventCount) (hi : j.succ ≤ i.castSucc),
      ∀ t ∈ Ico ((sliceHistory F s).time i.castSucc) ((sliceHistory F s).time i.succ),
      ∀ x ∈ riemannianBallOf (((sliceHistory F s).toHistory.event i).incoming.flow.metric t)
        (B.point i.castSucc hi (i.castSucc_lt_succ.le.trans (Fin.le_last _))) R,
        Real.sqrt (normSq0S (((sliceHistory F s).toHistory.event i).incoming.flow.metric t) x 4
          (((sliceHistory F s).toHistory.event i).incoming.flow.rm04 t x)) ≤ Bd := by
  intro i hi t ht
  have hts : (sliceHistory F s).time i.succ ≤ s.time :=
    ((sliceHistory F s).time_strictMono.monotone (Fin.le_last _)).trans
      (sliceSlab F s).lt.le
  have hmax : ∀ k : Fin ((sliceTowerHistory s).eventCount + 1),
      (sliceTowerHistory s).time k ≤ t → k ≤ towerIdx s i.castSucc := by
    intro k hk
    by_contra hlt
    have h1 : towerIdx s i.succ ≤ k := by
      have := not_le.mp hlt
      rw [Fin.lt_def] at this
      rw [Fin.le_def]
      have e1 : (towerIdx s i.castSucc).val = i.val := rfl
      have e2 : (towerIdx s i.succ).val = i.val + 1 := rfl
      omega
    have h2 := (sliceTowerHistory s).time_strictMono.monotone h1
    exact absurd (lt_of_lt_of_le ht.2 h2) (not_lt.mpr hk)
  have key := tube_stage s B htube t i.castSucc hi ht.1 (ht.2.le.trans hts) hmax
  exact sm_aux_S146 (sliceTowerHistory s) (towerIdx s i.castSucc)
    (Fin.castLE (Nat.le_of_lt_succ (sliceStage F s).isLt) i) (Fin.ext rfl) t R Bd _ key

theorem tube_out (s : RegularSlice F.observation) {j : Fin (sliceHistory F s).eventCount}
    {q : ((sliceHistory F s).toHistory.stage (Fin.last (sliceHistory F s).eventCount)).Carrier}
    (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
      (Fin.last (sliceHistory F s).eventCount) (Fin.le_last _) q) {R Bd : ℝ}
    (htube : ∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
      (hav : towerIdx s j.succ ≤ (sliceTowerHistory s).activeStage v)
      (hvt : (sliceTowerHistory s).activeStage v ≤
        towerIdx s (Fin.last (sliceHistory F s).eventCount)),
      v.val ≤ s.time →
      ∀ q ∈ riemannianBallOf
        ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v)
        ((towerTrace s B).point ((sliceTowerHistory s).activeStage v) hav hvt) R,
      Real.sqrt (normSq0S
        ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q 4
        (metricRm04At
          ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q)) ≤ Bd) :
    ∀ (i : Fin (sliceHistory F s).eventCount) (hi : j.succ ≤ i.castSucc),
      ∀ y ∈ riemannianBallOf ((sliceHistory F s).initialMetric i.succ)
        (B.point i.succ (hi.trans i.castSucc_lt_succ.le) (Fin.le_last _)) R,
        Real.sqrt (normSq0S ((sliceHistory F s).initialMetric i.succ) y 4
          (metricRm04At ((sliceHistory F s).initialMetric i.succ) y)) ≤ Bd := by
  intro i hi
  have hts : (sliceHistory F s).time i.succ ≤ s.time :=
    ((sliceHistory F s).time_strictMono.monotone (Fin.le_last _)).trans
      (sliceSlab F s).lt.le
  have key := tube_stage s B htube ((sliceHistory F s).time i.succ) i.succ
    (hi.trans i.castSucc_lt_succ.le) le_rfl hts
    (fun k hk => ((sliceTowerHistory s).time_strictMono.le_iff_le).mp hk)
  have e : (sliceTowerHistory s).stageMetric (towerIdx s i.succ)
      ((sliceHistory F s).time i.succ) =
      (sliceTowerHistory s).initialMetric (towerIdx s i.succ) :=
    _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.stageMetric_initial _ _
  rw [e] at key
  exact key

theorem tube (s : RegularSlice F.observation) {j : Fin (sliceHistory F s).eventCount}
    {q : ((sliceHistory F s).toHistory.stage (Fin.last (sliceHistory F s).eventCount)).Carrier}
    (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
      (Fin.last (sliceHistory F s).eventCount) (Fin.le_last _) q) {R Bd : ℝ}
    (htube : ∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
      (hav : towerIdx s j.succ ≤ (sliceTowerHistory s).activeStage v)
      (hvt : (sliceTowerHistory s).activeStage v ≤
        towerIdx s (Fin.last (sliceHistory F s).eventCount)),
      v.val ≤ s.time →
      ∀ q ∈ riemannianBallOf
        ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v)
        ((towerTrace s B).point ((sliceTowerHistory s).activeStage v) hav hvt) R,
      Real.sqrt (normSq0S
        ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q 4
        (metricRm04At
          ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q)) ≤ Bd) :
    ∀ t ∈ Icc ((sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount)) s.time,
      ∀ x ∈ riemannianBallOf ((sliceSlab F s).flow.metric t) q R,
        Real.sqrt (normSq0S ((sliceSlab F s).flow.metric t) x 4
          ((sliceSlab F s).flow.rm04 t x)) ≤ Bd := by
  intro t ht
  have hs1 : towerIdx s (Fin.last (sliceHistory F s).eventCount) = sliceStage F s :=
    Fin.ext rfl
  have hmax : ∀ k : Fin ((sliceTowerHistory s).eventCount + 1),
      (sliceTowerHistory s).time k ≤ t →
        k ≤ towerIdx s (Fin.last (sliceHistory F s).eventCount) := by
    intro k hk
    rw [hs1]
    exact (F.tower.history (sliceIndex F s)).toHistory.le_activeStage (sliceTime F s) k
      (hk.trans ht.2)
  have key := tube_stage s B htube t (Fin.last _) (Fin.le_last _) ht.1 ht.2 hmax
  have hq : B.point (Fin.last (sliceHistory F s).eventCount) (Fin.le_last _) (Fin.le_last _) = q :=
    B.endpoint_eq
  rw [hq] at key
  have hm : (sliceTowerHistory s).stageMetric (towerIdx s (Fin.last (sliceHistory F s).eventCount)) t =
      (sliceSlab F s).flow.metric t := (sliceSlab_metric F s t).symm
  rw [hm] at key
  intro x hx
  have h' := key x hx
  rwa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply]

end DifferentialGeometry.RicciFlow.LongTime
