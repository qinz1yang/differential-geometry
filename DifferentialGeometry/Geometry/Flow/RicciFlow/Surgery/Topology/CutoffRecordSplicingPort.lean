module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffParameterGluing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordEventExtension
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordEventExtension

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology (CutoffFields)
open DifferentialGeometry.RicciFlow.Surgery.Topology.CutoffFields (transport)

private theorem transport_nominalRadius_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : EventData.MetricCutCapEvent P Q a s} {E' : EventData.MetricCutCapEvent P' Q' a' s'}
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E)
    {F : {δ : ℝ} → {k : ℕ} → DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric δ k → ℝ → Type u}
    {F' : {δ : ℝ} → {k : ℕ} → DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E'.terminal.metric δ k → ℝ → Type u}
    (hF : ∀ {δ r : ℝ} {k : ℕ}
      {N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric δ k} {N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E'.terminal.metric δ k},
      HEq N' N → F N r → F' N' r)
    {p : CutoffParameters} (R : CutoffFields E F p) :
    HEq (CutoffFields.nominalRadius
        (CutoffFields.transport (F := F) (F' := F') hP hQ ha hs hE hF R))
      (CutoffFields.nominalRadius R) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  rfl

theorem GeometricCutoffRecord.appendEvent_nominalRadius_heq
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {H : RetainedCoreHistory.{u}} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H.toHistory i p) :
    HEq (GeometricCutoffRecord.appendEvent hs E hinit R).nominalRadius R.nominalRadius := by
  exact transport_nominalRadius_heq _ _ _ _ _ _ _

theorem RetainedCoreHistory.exists_cutoff_records_at_appendEvent_spliceAfter
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hfuture : H.horizon < s)
    {p q : CutoffParameters}
    (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (new : GeometricCutoffRecord (H.appendEvent hs E hinit).toHistory
      (Fin.last H.eventCount) q)
    (hstatic : q.fixed = p.fixed ∧ q.modelRadius = p.modelRadius ∧
      q.modelOrder = p.modelOrder ∧ q.modelAccuracy = p.modelAccuracy ∧
      q.recenterConstant = p.recenterConstant) :
    ∃ R : ∀ i : Fin (H.appendEvent hs E hinit).eventCount,
        GeometricCutoffRecord (H.appendEvent hs E hinit).toHistory i
          (p.spliceAfter q H.horizon),
      (∀ i : Fin H.eventCount,
        HEq (R i.castSucc).nominalRadius (old i).nominalRadius ∧
        HEq (R i.castSucc).delta (old i).delta ∧
        HEq (R i.castSucc).order (old i).order ∧
        HEq (R i.castSucc).neck (old i).neck ∧
        HEq (R i.castSucc).static (old i).static) ∧
      HEq (R (Fin.last H.eventCount)).nominalRadius new.nominalRadius ∧
      HEq (R (Fin.last H.eventCount)).delta new.delta ∧
      HEq (R (Fin.last H.eventCount)).order new.order ∧
      HEq (R (Fin.last H.eventCount)).neck new.neck ∧
      HEq (R (Fin.last H.eventCount)).static new.static := by
  let K := H.appendEvent hs E hinit
  have htime : K.toHistory.time (Fin.last H.eventCount).succ = s :=
    H.appendEvent_time_last hs E hinit
  have hnewtime : H.horizon < K.toHistory.time (Fin.last H.eventCount).succ := by
    rw [htime]
    exact hfuture
  have holdtime (i : Fin H.eventCount) : K.toHistory.time i.castSucc.succ ≤ H.horizon := by
    have ht : K.toHistory.time i.castSucc.succ = H.time i.succ :=
      H.appendEvent_time_castSucc hs E hinit i.succ
    rw [ht]
    exact (H.time_strictMono.monotone (Fin.le_last i.succ)).trans H.time_le_horizon
  let Rnew := new.spliceAfterParametersOfLT hstatic hnewtime
  let Rold (i : Fin H.eventCount) :=
    ((old i).appendEvent hs E hinit).spliceAfterParametersOfLE (q := q) (holdtime i)
  let R : ∀ i : Fin (H.eventCount + 1),
      GeometricCutoffRecord K.toHistory i (p.spliceAfter q H.horizon) :=
    Fin.lastCases Rnew Rold
  have hRold (i : Fin H.eventCount) : R i.castSucc = Rold i := Fin.lastCases_castSucc i
  have hRnew : R (Fin.last H.eventCount) = Rnew := Fin.lastCases_last
  refine ⟨R, ?_, ?_⟩
  · intro i
    rw [hRold]
    have hp := ((old i).appendEvent hs E hinit).spliceAfterParametersOfLE_preserves
      (q := q) (holdtime i)
    exact ⟨(heq_of_eq hp.1).trans ((old i).appendEvent_nominalRadius_heq hs E hinit),
      (heq_of_eq hp.2.1).trans ((old i).appendEvent_delta_heq hs E hinit),
      (heq_of_eq hp.2.2.1).trans ((old i).appendEvent_order_heq hs E hinit),
      hp.2.2.2.1.trans ((old i).appendEvent_neck_heq hs E hinit),
      hp.2.2.2.2.trans ((old i).appendEvent_static_heq hs E hinit)⟩
  · rw [hRnew]
    have hp := new.spliceAfterParametersOfLT_preserves hstatic hnewtime
    exact ⟨heq_of_eq hp.1, heq_of_eq hp.2.1, heq_of_eq hp.2.2.1,
      hp.2.2.2.1, hp.2.2.2.2⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
