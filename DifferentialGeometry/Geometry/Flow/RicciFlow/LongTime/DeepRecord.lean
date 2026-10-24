import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DeepTransportHistory
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def GeometricCutoffRecord.DeepNecks {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : CutoffParameters} (θ : ℝ) (G : GeometricCutoffRecord H i p) : Prop :=
  ∀ α : (H.event i).transition.trace.tubes.Index,
    Nonempty (IncomingBackwardNeckDeep H i (G.neck α) (G.nominalRadius ⟨α⟩) θ)

theorem recordHypFar_iff_deepNecks {θ : ℝ} {H : RetainedCoreHistory.{u}}
    {p : CutoffParameters}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p} :
    RecordHypFar θ H records ↔
      (∀ i, (records i).DeepNecks θ) ∧ RadialWindows H records :=
  Iff.rfl

theorem GeometricCutoffRecord.nominalRadius_eq_of_scale {H : ObservedHistory.{u}}
    {i : Fin H.eventCount} {p : CutoffParameters} (G : GeometricCutoffRecord H i p) {Q : ℝ}
    (α : (H.event i).transition.trace.tubes.Index) (hscale : (G.neck α).scale = Q) :
    G.nominalRadius ⟨α⟩ = Real.sqrt Q⁻¹ := by
  have h := G.scale_eq α
  rw [hscale] at h
  rw [h, inv_inv, Real.sqrt_sq (G.nominal_pos _).le]

private theorem deep_of_neck_heq_aux_C12X {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {θ r δ : ℝ} {k : ℕ} {d : (H.event i).transition.trace.tubes.Index → ℝ}
    {o : (H.event i).transition.trace.tubes.Index → ℕ}
    (F : ∀ α, NormalizedNeck (H.event i).terminal.metric (d α) (o α))
    (N : (H.event i).transition.trace.tubes.Index →
      NormalizedNeck (H.event i).terminal.metric δ k)
    (hd : d = fun _ => δ) (ho : o = fun _ => k) (hF : HEq F N)
    (α : (H.event i).transition.trace.tubes.Index)
    (hD : Nonempty (IncomingBackwardNeckDeep H i (N α) r θ)) :
    Nonempty (IncomingBackwardNeckDeep H i (F α) r θ) := by
  subst hd ho
  cases eq_of_heq hF
  exact hD

theorem GeometricCutoffRecord.deepNecks_of_neck_heq {H : ObservedHistory.{u}}
    {i : Fin H.eventCount} {p : CutoffParameters} {θ δ Q : ℝ} {k : ℕ}
    (G : GeometricCutoffRecord H i p)
    (Nrecord : (H.event i).transition.trace.tubes.Index →
      NormalizedNeck (H.event i).terminal.metric δ k)
    (hδ : G.delta = fun _ => δ) (hk : G.order = fun _ => k) (hN : HEq G.neck Nrecord)
    (hscale : ∀ α, (G.neck α).scale = Q)
    (hD : ∀ α, Nonempty (IncomingBackwardNeckDeep H i (Nrecord α) (Real.sqrt Q⁻¹) θ)) :
    G.DeepNecks θ := by
  intro α
  rw [G.nominalRadius_eq_of_scale α (hscale α)]
  exact deep_of_neck_heq_aux_C12X G.neck Nrecord hδ hk hN α (hD α)

private theorem deep_of_family_heq_aux_C12X
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : MetricCutCapEvent P Q a s} {E' : MetricCutCapEvent P' Q' a' s'}
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E)
    {d : E.transition.trace.tubes.Index → ℝ} {o : E.transition.trace.tubes.Index → ℕ}
    {d' : E'.transition.trace.tubes.Index → ℝ} {o' : E'.transition.trace.tubes.Index → ℕ}
    (nom : Nonempty E.transition.trace.tubes.Index → ℝ)
    (nom' : Nonempty E'.transition.trace.tubes.Index → ℝ)
    (F : ∀ α, NormalizedNeck E.terminal.metric (d α) (o α))
    (F' : ∀ α, NormalizedNeck E'.terminal.metric (d' α) (o' α))
    (hnom : HEq nom' nom) (hd : HEq d' d) (ho : HEq o' o) (hF : HEq F' F)
    (M : ∀ {δ : ℝ} {k : ℕ}, NormalizedNeck E.terminal.metric δ k → ℝ → Prop)
    (M' : ∀ {δ : ℝ} {k : ℕ}, NormalizedNeck E'.terminal.metric δ k → ℝ → Prop)
    (T : ∀ {δ : ℝ} {k : ℕ} (N : NormalizedNeck E.terminal.metric δ k)
      (N' : NormalizedNeck E'.terminal.metric δ k) (r : ℝ), HEq N' N → M N r → M' N' r)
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

theorem GeometricCutoffRecord.deepNecks_of_heq {H : ObservedHistory.{u}}
    {i : Fin H.eventCount} {θ : ℝ} {p p' : CutoffParameters}
    (G : GeometricCutoffRecord H i p) (R : GeometricCutoffRecord H i p')
    (hnom : HEq R.nominalRadius G.nominalRadius) (hd : HEq R.delta G.delta)
    (ho : HEq R.order G.order) (hN : HEq R.neck G.neck) (h : G.DeepNecks θ) :
    R.DeepNecks θ :=
  deep_of_family_heq_aux_C12X rfl rfl rfl rfl HEq.rfl G.nominalRadius R.nominalRadius G.neck
    R.neck hnom hd ho hN (fun N r => Nonempty (IncomingBackwardNeckDeep H i N r θ))
    (fun N r => Nonempty (IncomingBackwardNeckDeep H i N r θ))
    (fun N N' _ hN' hD => by cases eq_of_heq hN'; exact hD) h

theorem GeometricCutoffRecord.deepNecks_appendEvent_castSucc
    {Q : OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {θ : ℝ} {p p' : CutoffParameters} (i : Fin H.eventCount)
    (old : GeometricCutoffRecord H.toHistory i p)
    (R : GeometricCutoffRecord (H.appendEvent hs E hinit).toHistory i.castSucc p')
    (hnom : HEq R.nominalRadius old.nominalRadius) (hd : HEq R.delta old.delta)
    (ho : HEq R.order old.order) (hN : HEq R.neck old.neck)
    (h : old.DeepNecks θ) : R.DeepNecks θ := by
  have hE : HEq ((H.appendEvent hs E hinit).toHistory.event i.castSucc)
      (H.toHistory.event i) := by
    change HEq ((H.extendCoreEventFamily E i.castSucc).toMetricCutCapEvent)
      (H.toHistory.event i)
    exact (heq_of_eq (H.extendCoreEventFamily_toMetricCutCapEvent E i.castSucc)).trans
      (H.toHistory.appendEvent_event_castSucc_heq hs E.toMetricCutCapEvent hinit i)
  exact deep_of_family_heq_aux_C12X
    (H.appendEvent_stage_castSucc hs E hinit i.castSucc)
    (H.appendEvent_stage_castSucc hs E hinit i.succ)
    (H.appendEvent_time_castSucc hs E hinit i.castSucc)
    (H.appendEvent_time_castSucc hs E hinit i.succ) hE
    old.nominalRadius R.nominalRadius old.neck R.neck hnom hd ho hN
    (fun N r => Nonempty (IncomingBackwardNeckDeep H.toHistory i N r θ))
    (fun N' r => Nonempty (IncomingBackwardNeckDeep (H.appendEvent hs E hinit).toHistory
      i.castSucc N' r θ))
    (fun _ _ _ hN' hD => hD.map (IncomingBackwardNeckDeep.appendEvent_C12X H hs E hinit hN'))
    h

theorem RecordHypFar.appendEvent_family
    {Q : OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {θ : ℝ} {p q p' : CutoffParameters}
    (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (new : GeometricCutoffRecord (H.appendEvent hs E hinit).toHistory (Fin.last H.eventCount) q)
    (records : ∀ i : Fin (H.appendEvent hs E hinit).eventCount,
      GeometricCutoffRecord (H.appendEvent hs E hinit).toHistory i p')
    (hOld : ∀ i : Fin H.eventCount,
      HEq (records i.castSucc).nominalRadius (old i).nominalRadius ∧
      HEq (records i.castSucc).delta (old i).delta ∧
      HEq (records i.castSucc).order (old i).order ∧
      HEq (records i.castSucc).neck (old i).neck ∧
      HEq (records i.castSucc).static (old i).static)
    (hNewNominal : HEq (records (Fin.last H.eventCount)).nominalRadius new.nominalRadius)
    (hNewDelta : HEq (records (Fin.last H.eventCount)).delta new.delta)
    (hNewOrder : HEq (records (Fin.last H.eventCount)).order new.order)
    (hNewNeck : HEq (records (Fin.last H.eventCount)).neck new.neck)
    (hold : ∀ i, (old i).DeepNecks θ) (hnew : new.DeepNecks θ)
    (hradial : RadialWindows (H.appendEvent hs E hinit) records) :
    RecordHypFar θ (H.appendEvent hs E hinit) records := by
  refine ⟨fun i => ?_, hradial⟩
  cases i using Fin.lastCases with
  | last =>
    exact new.deepNecks_of_heq _ hNewNominal hNewDelta hNewOrder hNewNeck hnew
  | cast i =>
    exact GeometricCutoffRecord.deepNecks_appendEvent_castSucc H hs E hinit i (old i) _
      (hOld i).1 (hOld i).2.1 (hOld i).2.2.1 (hOld i).2.2.2.1 (hold i)

theorem GeometricCutoffRecord.deepNecks_extendHorizon {H : RetainedCoreHistory.{u}}
    (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {i : Fin H.eventCount} {p : CutoffParameters} {θ : ℝ}
    (R : GeometricCutoffRecord H.toHistory i p) (h : R.DeepNecks θ) :
    (GeometricCutoffRecord.extendHorizon T hT S hS R).DeepNecks θ := by
  intro α
  obtain ⟨D⟩ := h α
  exact ⟨IncomingBackwardNeckDeep.ofInitialEmbedding_C12X
    (H := H.toHistory) (J := (H.extendHorizon T hT S hS).toHistory) le_rfl (fun _ => rfl)
    (fun _ => rfl)
    (fun _ => HEq.rfl) HEq.rfl D⟩

theorem RecordHypFar.extendHorizon {H : RetainedCoreHistory.{u}}
    (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {p : CutoffParameters} {θ : ℝ}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    (h : RecordHypFar θ H records) :
    RecordHypFar θ (H.extendHorizon T hT S hS)
      (fun i => GeometricCutoffRecord.extendHorizon T hT S hS (records i)) :=
  ⟨fun i => (records i).deepNecks_extendHorizon T hT S hS (h.1 i), h.2⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
