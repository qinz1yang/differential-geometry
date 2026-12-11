module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DeepTransportHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorInitialCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DeepTranslate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery

universe u

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.deepNecks_restrictModelWindow {H : EventData.ObservedHistory.{u}}
    {i : Fin H.eventCount} {p : Surgery.Topology.CutoffParameters} {D ε θ : ℝ} {m : ℕ}
    (R : Surgery.Topology.GeometricCutoffRecord H i p) (hR : ∀ b, (R.static b).hasCanonicalWindow)
    (hD : 0 < D) (hDp : D ≤ p.modelRadius) (hm : m ≤ p.modelOrder)
    (hε : p.modelAccuracy ≤ ε) (h : R.DeepNecks θ) :
    (R.restrictModelWindow hR hD hDp hm hε).DeepNecks θ :=
  h

private theorem deep_join_family
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : EventData.MetricCutCapEvent P Q a s} {E' : EventData.MetricCutCapEvent P' Q' a' s'}
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E)
    {d : E.transition.trace.tubes.Index → ℝ} {o : E.transition.trace.tubes.Index → ℕ}
    {d' : E'.transition.trace.tubes.Index → ℝ} {o' : E'.transition.trace.tubes.Index → ℕ}
    (nom : Nonempty E.transition.trace.tubes.Index → ℝ)
    (nom' : Nonempty E'.transition.trace.tubes.Index → ℝ)
    (F : ∀ α, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric (d α) (o α))
    (F' : ∀ α, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E'.terminal.metric (d' α) (o' α))
    (hnom : HEq nom' nom) (hd : HEq d' d) (ho : HEq o' o) (hF : HEq F' F)
    (M : ∀ {δ : ℝ} {k : ℕ}, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric δ k → ℝ → Prop)
    (M' : ∀ {δ : ℝ} {k : ℕ}, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E'.terminal.metric δ k → ℝ → Prop)
    (T : ∀ {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric δ k)
      (N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E'.terminal.metric δ k) (r : ℝ), HEq N' N → M N r → M' N' r)
    (h : ∀ α, M (F α) (nom ⟨α⟩)) : ∀ α', M' (F' α') (nom' ⟨α'⟩) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  cases eq_of_heq hd
  cases eq_of_heq ho
  cases eq_of_heq hF
  cases eq_of_heq hnom
  exact fun α => T (F α) (F α) _ HEq.rfl (h α)

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.deepNecks_rawInitialPrefix {H J : Surgery.Topology.RetainedCoreHistory.{u}}
    (I : RawInitialPrefix H J) {θ : ℝ} {p p' : Surgery.Topology.CutoffParameters} (i : Fin H.eventCount)
    (old : Surgery.Topology.GeometricCutoffRecord H.toHistory i p)
    (R : Surgery.Topology.GeometricCutoffRecord J.toHistory (i.castLE I.count_le) p')
    (hnom : HEq R.nominalRadius old.nominalRadius) (hd : HEq R.delta old.delta)
    (ho : HEq R.order old.order) (hN : HEq R.neck old.neck)
    (h : old.DeepNecks θ) : R.DeepNecks θ := by
  have hevent (j : Fin H.eventCount) :
      HEq (J.toHistory.event (j.castLE I.count_le)) (H.toHistory.event j) :=
    metricCutCapEvent_heq_of_retainedCoreEvent_heq (I.stage_eq j.castSucc) (I.stage_eq j.succ)
      (I.time_eq j.castSucc) (I.time_eq j.succ) (I.event_heq j)
  exact deep_join_family (I.stage_eq i.castSucc) (I.stage_eq i.succ)
    (I.time_eq i.castSucc) (I.time_eq i.succ) (hevent i)
    old.nominalRadius R.nominalRadius old.neck R.neck hnom hd ho hN
    (fun N r => Nonempty (Surgery.Topology.IncomingBackwardNeckDeep H.toHistory i N r θ))
    (fun N' r => Nonempty (Surgery.Topology.IncomingBackwardNeckDeep J.toHistory (i.castLE I.count_le) N' r θ))
    (fun _ _ _ hN' hD => hD.map (Surgery.Topology.IncomingBackwardNeckDeep.ofInitialEmbedding
      (H := H.toHistory) (J := J.toHistory) I.count_le I.time_eq I.stage_eq hevent hN'))
    h

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.deepNecks_affineEventPrefix {K J : Surgery.Topology.RetainedCoreHistory.{u}}
    {c : ℝ} {offset : ℕ} (A : AffineEventPrefix K J c offset (Fin.last K.eventCount))
    (hc : 0 ≤ c) {θ : ℝ} {p p' : Surgery.Topology.CutoffParameters} (i : Fin K.eventCount)
    (tail : Surgery.Topology.GeometricCutoffRecord K.toHistory i p)
    (R : Surgery.Topology.GeometricCutoffRecord J.toHistory (A.eventIndex i) p')
    (hnom : HEq R.nominalRadius tail.nominalRadius) (hd : HEq R.delta tail.delta)
    (ho : HEq R.order tail.order) (hN : HEq R.neck tail.neck)
    (h : tail.DeepNecks θ) : R.DeepNecks θ := by
  have hE : HEq (J.toHistory.event (A.eventIndex i))
      (translateRetainedCoreEvent (K.coreEvent i) c).toMetricCutCapEvent :=
    metricCutCapEvent_heq_of_retainedCoreEvent_heq (A.stage_eq i.castSucc) (A.stage_eq i.succ)
      (A.time_eq i.castSucc) (A.time_eq i.succ) (A.event_heq i)
  let F : ∀ α, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (translateRetainedCoreEvent (K.coreEvent i) c).terminal.metric
      (tail.delta α) (tail.order α) :=
    fun α => translateTerminalNeck (K.coreEvent i) c (tail.neck α)
  have hFK : HEq F tail.neck := by
    refine Function.hfunext rfl fun α α' hα => ?_
    cases eq_of_heq hα
    exact translateTerminalNeck_heq (K.coreEvent i) c (tail.neck α)
  exact deep_join_family (A.stage_eq i.castSucc) (A.stage_eq i.succ)
    (A.time_eq i.castSucc) (A.time_eq i.succ) hE
    tail.nominalRadius R.nominalRadius F R.neck hnom hd ho (hN.trans hFK.symm)
    (fun {δ} {k} N r => ∃ N₀ : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (K.coreEvent i).terminal.metric δ k,
      HEq N N₀ ∧ Nonempty (Surgery.Topology.IncomingBackwardNeckDeep K.toHistory i N₀ r θ))
    (fun N' r => Nonempty (Surgery.Topology.IncomingBackwardNeckDeep J.toHistory (A.eventIndex i) N' r θ))
    (fun _ _ _ hN' ⟨_, h₀, hD⟩ =>
      hD.map (AffineEventPrefix.translateBackwardNeckDeep A hc (hN'.trans h₀)))
    (fun α => ⟨tail.neck α, translateTerminalNeck_heq (K.coreEvent i) c (tail.neck α), h α⟩)

theorem deepNecks_join {H K J : Surgery.Topology.RetainedCoreHistory.{u}} {c : ℝ}
    (A : AffineEventPrefix K J c H.eventCount (Fin.last K.eventCount)) (hc : 0 ≤ c)
    (I : RawInitialPrefix H J) (hn : H.eventCount ≤ J.eventCount) {θ : ℝ}
    {pH pK q : Surgery.Topology.CutoffParameters}
    (old : ∀ i : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H.toHistory i pH)
    (tail : ∀ i : Fin K.eventCount, Surgery.Topology.GeometricCutoffRecord K.toHistory i pK)
    (records : ∀ j : Fin J.eventCount, Surgery.Topology.GeometricCutoffRecord J.toHistory j q)
    (hOld : ∀ i : Fin H.eventCount,
      HEq (records (i.castLE hn)).nominalRadius (old i).nominalRadius ∧
      HEq (records (i.castLE hn)).delta (old i).delta ∧
      HEq (records (i.castLE hn)).order (old i).order ∧
      HEq (records (i.castLE hn)).neck (old i).neck)
    (hTail : ∀ i : Fin K.eventCount,
      HEq (records (A.eventIndex i)).nominalRadius (tail i).nominalRadius ∧
      HEq (records (A.eventIndex i)).delta (tail i).delta ∧
      HEq (records (A.eventIndex i)).order (tail i).order ∧
      HEq (records (A.eventIndex i)).neck (tail i).neck)
    (hold : ∀ i, (old i).DeepNecks θ) (htail : ∀ i, (tail i).DeepNecks θ) :
    ∀ j, (records j).DeepNecks θ := by
  rintro ⟨j, hj⟩
  by_cases hjH : j < H.eventCount
  · let i : Fin H.eventCount := ⟨j, hjH⟩
    exact Surgery.Topology.GeometricCutoffRecord.deepNecks_rawInitialPrefix I i (old i) (records ⟨j, hj⟩)
      (hOld i).1 (hOld i).2.1 (hOld i).2.2.1 (hOld i).2.2.2 (hold i)
  · have hcount := A.count_eq
    have hjK : j - H.eventCount < K.eventCount := by
      simp only [Fin.val_last] at hcount
      omega
    let i : Fin K.eventCount := ⟨j - H.eventCount, hjK⟩
    have hji : A.eventIndex i = ⟨j, hj⟩ := by
      apply Fin.ext
      change H.eventCount + (j - H.eventCount) = j
      omega
    rw [← hji]
    exact Surgery.Topology.GeometricCutoffRecord.deepNecks_affineEventPrefix A hc i (tail i)
      (records (A.eventIndex i)) (hTail i).1 (hTail i).2.1 (hTail i).2.2.1 (hTail i).2.2.2
      (htail i)

end DifferentialGeometry.RicciFlow.LongTime

end
