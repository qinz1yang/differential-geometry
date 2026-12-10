module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Topology.ThreeManifold.EventData.BallTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsePrefix.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.ParabolicBallPresentation
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsePrefix.Basic
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsingPresentation.Basic

@[expose] public section

run_cmd
  Lean.Elab.Command.elabOpenPrivateLike
    #[Lean.mkIdent `lift_restricted_time] none
    (some #[Lean.mkIdent `DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsePrefix.Basic])
    fun original _ _ => do
      let info ← Lean.getConstInfo original
      let name := `DifferentialGeometry.RicciFlow.Surgery.History.liftRestrictedTime
      Lean.Elab.Command.liftCoreM do
        let declaration := Lean.Declaration.defnDecl {
          name := name
          levelParams := info.levelParams
          type := info.type
          value := Lean.mkConst original (info.levelParams.map Lean.mkLevelParam)
          hints := Lean.ReducibilityHints.abbrev
          safety := Lean.DefinitionSafety.safe }
        Lean.addDecl declaration (forceExpose := true)
        Lean.compileDecl declaration
      pure name



noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology (cast_point cast_point_heq restricted_controlled_ball)
open DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage (metricBall_heq)
open DifferentialGeometry.RicciFlow.Surgery.Topology (curvature_normSq_eq_of_metric_heq)
open DifferentialGeometry.RicciFlow.Surgery.Topology (BackwardPointTrace.point_heq)
open DifferentialGeometry.RicciFlow.Surgery.Topology (regularCrossing_iff_of_samePresentation)
open DifferentialGeometry.RicciFlow.Surgery.Topology (terminal_curvature_normSq_eq_of_samePresentation)


theorem regularCrossing_iff_of_samePresentation_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : EventData.MetricCutCapEvent P Q a s} {F : EventData.MetricCutCapEvent P' Q' a' s'}
    (R : E.SamePresentation F)
    {p : P.Carrier} {q : Q.Carrier} {p' : P'.Carrier} {q' : Q'.Carrier}
    (hp : HEq p p') (hq : HEq q q') :
    E.RegularCrossing p q ↔ F.RegularCrossing p' q' := by
  cases R.incomingStage_eq
  cases R.outgoingStage_eq
  cases R.leftTime_eq
  cases R.eventTime_eq
  have hpp : p = p' := eq_of_heq hp
  subst p'
  have hqq : q = q' := eq_of_heq hq
  subst q'
  exact regularCrossing_iff_of_samePresentation R p q

private def restrictedStageIndex (H : EventData.ObservedHistory.{u})
    (a : Icc (0 : ℝ) H.horizon) (t : Icc (0 : ℝ) (H.restrict a).horizon)
    (j : Fin (H.eventCount + 1)) (hj : j ≤ H.activeStage (History.liftRestrictedTime H a t)) :
    Fin ((H.restrict a).eventCount + 1) :=
  ⟨j.val, Nat.lt_succ_of_le
    (hj.trans (H.activeStage_mono (show History.liftRestrictedTime H a t ≤ a from t.2.2)))⟩

private theorem restrictedStageIndex_first (H : EventData.ObservedHistory.{u})
    (a : Icc (0 : ℝ) H.horizon)
    (s t : Icc (0 : ℝ) (H.restrict a).horizon)
    (j : Fin (H.eventCount + 1))
    (hf : H.activeStage (History.liftRestrictedTime H a s) ≤ j)
    (hl : j ≤ H.activeStage (History.liftRestrictedTime H a t)) :
    (H.restrict a).activeStage s ≤ restrictedStageIndex H a t j hl := by
  change ((H.restrict a).activeStage s).val ≤ j.val
  exact (congrArg Fin.val (H.restrict_activeStage a s)).trans_le
    (Fin.le_def.mp hf)

private theorem restrictedStageIndex_last (H : EventData.ObservedHistory.{u})
    (a : Icc (0 : ℝ) H.horizon) (t : Icc (0 : ℝ) (H.restrict a).horizon)
    (j : Fin (H.eventCount + 1))
    (hl : j ≤ H.activeStage (History.liftRestrictedTime H a t)) :
    restrictedStageIndex H a t j hl ≤ (H.restrict a).activeStage t := by
  change j.val ≤ ((H.restrict a).activeStage t).val
  exact (Fin.le_def.mp hl).trans_eq
    (congrArg Fin.val (H.restrict_activeStage a t)).symm

private def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.extendRestrictedBackwardPointTrace (H : EventData.ObservedHistory.{u})
    (a : Icc (0 : ℝ) H.horizon)
    (s t : Icc (0 : ℝ) (H.restrict a).horizon) (hst : s ≤ t)
    {x : ((H.restrict a).stageAt t).Carrier}
    {x' : (H.stageAt (History.liftRestrictedTime H a t)).Carrier} (hx : HEq x x')
    (A : BackwardPointTrace (H.restrict a) ((H.restrict a).activeStage s)
      ((H.restrict a).activeStage t) ((H.restrict a).activeStage_mono hst) x) :
    BackwardPointTrace H (H.activeStage (History.liftRestrictedTime H a s))
      (H.activeStage (History.liftRestrictedTime H a t)) (H.activeStage_mono (by exact hst)) x' := by
  refine {
    point := fun j hf hl => A.point (restrictedStageIndex H a t j hl)
      (restrictedStageIndex_first H a s t j hf hl)
      (restrictedStageIndex_last H a t j hl)
    endpoint_eq := ?_
    crossing := ?_ }
  · have hi : restrictedStageIndex H a t
        (H.activeStage (History.liftRestrictedTime H a t)) le_rfl =
        (H.restrict a).activeStage t :=
      Fin.ext (congrArg Fin.val (H.restrict_activeStage a t)).symm
    exact eq_of_heq ((BackwardPointTrace.point_heq A hi _ _
      ((H.restrict a).activeStage_mono hst) le_rfl).trans
      ((heq_of_eq A.endpoint_eq).trans hx))
  · intro i hf hl
    have ht : H.activeStage (History.liftRestrictedTime H a t) ≤ H.activeStage a :=
      H.activeStage_mono (show History.liftRestrictedTime H a t ≤ a from t.2.2)
    let i' : Fin (H.restrict a).eventCount :=
      ⟨i.val, lt_of_lt_of_le i.castSucc_lt_succ (hl.trans ht)⟩
    have hf' : (H.restrict a).activeStage s ≤ i'.castSucc := by
      change ((H.restrict a).activeStage s).val ≤ i.val
      exact (congrArg Fin.val (H.restrict_activeStage a s)).trans_le
        (Fin.le_def.mp hf)
    have hl' : i'.succ ≤ (H.restrict a).activeStage t := by
      change i.val + 1 ≤ ((H.restrict a).activeStage t).val
      exact (Fin.le_def.mp hl).trans_eq
        (congrArg Fin.val (H.restrict_activeStage a t)).symm
    exact A.crossing i' hf' hl'

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isRmControlled_extendRestrictedBackwardPointTrace (H : EventData.ObservedHistory.{u})
    (a : Icc (0 : ℝ) H.horizon)
    (s t : Icc (0 : ℝ) (H.restrict a).horizon) (hst : s ≤ t)
    {x : ((H.restrict a).stageAt t).Carrier}
    {x' : (H.stageAt (History.liftRestrictedTime H a t)).Carrier} (hx : HEq x x')
    (A : BackwardPointTrace (H.restrict a) ((H.restrict a).activeStage s)
      ((H.restrict a).activeStage t) ((H.restrict a).activeStage_mono hst) x)
    {r : ℝ} (hA : A.isRmControlled (a := s) (t := t) (hat := hst) r) :
    (EventData.ObservedHistory.extendRestrictedBackwardPointTrace H a s t hst hx A).isRmControlled
      (a := History.liftRestrictedTime H a s) (t := History.liftRestrictedTime H a t)
      (hat := by exact hst) r := by
  let B := EventData.ObservedHistory.extendRestrictedBackwardPointTrace H a s t hst hx A
  constructor
  · intro v hsv hvt
    let vR : Icc (0 : ℝ) (H.restrict a).horizon :=
      ⟨v.1, v.2.1, hvt.trans t.2.2⟩
    have hp : HEq
        (B.point (H.activeStage v) (H.activeStage_mono hsv) (H.activeStage_mono hvt))
        (A.point ((H.restrict a).activeStage vR)
          ((H.restrict a).activeStage_mono (by exact hsv))
          ((H.restrict a).activeStage_mono (by exact hvt))) := by
      exact BackwardPointTrace.point_heq A
        (Fin.ext (congrArg Fin.val (H.restrict_activeStage a vR)).symm) _ _ _ _
    have hm := curvature_normSq_eq_of_metric_heq (H.restrict_stageAt a vR)
      ((H.restrict a).stageMetric ((H.restrict a).activeStage vR) v)
      (H.stageMetric (H.activeStage v) v) (H.restrict_sliceMetric a vR) hp.symm
    change r ^ 4 * normSq0S (H.stageMetric (H.activeStage v) v)
      (B.point (H.activeStage v) (H.activeStage_mono hsv) (H.activeStage_mono hvt)) 4
      (metricRm04At (H.stageMetric (H.activeStage v) v)
        (B.point (H.activeStage v) (H.activeStage_mono hsv) (H.activeStage_mono hvt))) ≤ 1
    rw [← hm]
    exact hA.1 vR hsv hvt
  · intro i hf hl
    have ht : H.activeStage (History.liftRestrictedTime H a t) ≤ H.activeStage a :=
      H.activeStage_mono (show History.liftRestrictedTime H a t ≤ a from t.2.2)
    let i' : Fin (H.restrict a).eventCount :=
      ⟨i.val, lt_of_lt_of_le i.castSucc_lt_succ (hl.trans ht)⟩
    have hf' : (H.restrict a).activeStage s ≤ i'.castSucc := by
      change ((H.restrict a).activeStage s).val ≤ i.val
      exact (congrArg Fin.val (H.restrict_activeStage a s)).trans_le
        (Fin.le_def.mp hf)
    have hl' : i'.succ ≤ (H.restrict a).activeStage t := by
      change i.val + 1 ≤ ((H.restrict a).activeStage t).val
      exact (Fin.le_def.mp hl).trans_eq
        (congrArg Fin.val (H.restrict_activeStage a t)).symm
    exact hA.2 i' hf' hl'

theorem isParabolicallyRmControlledBall_of_restrict (H : EventData.ObservedHistory.{u})
    (a : Icc (0 : ℝ) H.horizon) (t : Icc (0 : ℝ) (H.restrict a).horizon)
    (p : ((H.restrict a).stageAt t).Carrier)
    (p' : (H.stageAt (History.liftRestrictedTime H a t)).Carrier) (hp : HEq p p')
    {r : ℝ} (hball : (H.restrict a).isParabolicallyRmControlledBall t p r) :
    H.isParabolicallyRmControlledBall (History.liftRestrictedTime H a t) p' r := by
  obtain ⟨hr, s, hst, hleft, htraces⟩ := hball
  refine ⟨hr, History.liftRestrictedTime H a s, hst, hleft, ?_⟩
  intro x' hx'
  let x := cast_point (H.restrict_stageAt a t).symm x'
  have hxx' : HEq x x' := cast_point_heq (H.restrict_stageAt a t).symm x'
  have hx : x ∈ riemannianBallOf
      ((H.restrict a).stageMetric ((H.restrict a).activeStage t) t) p r :=
    (metricBall_heq (H.restrict_stageAt a t)
      (H.restrict_sliceMetric a t) hp hxx' r).mpr hx'
  obtain ⟨A, hA⟩ := htraces x hx
  exact ⟨EventData.ObservedHistory.extendRestrictedBackwardPointTrace H a s t hst hxx' A,
    EventData.ObservedHistory.isRmControlled_extendRestrictedBackwardPointTrace H a s t hst hxx' A hA⟩

theorem isParabolicallyRmControlledBall_iff_of_isPrefixOf
    {H J : EventData.ObservedHistory.{u}} (hp : H.IsPrefixOf J)
    (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
    (q : (J.stageAt ⟨t.1, t.2.1, t.2.2.trans hp.horizon_le⟩).Carrier)
    (hpq : HEq q p) (r : ℝ) :
    J.isParabolicallyRmControlledBall ⟨t.1, t.2.1, t.2.2.trans hp.horizon_le⟩ q r ↔
      H.isParabolicallyRmControlledBall t p r := by
  let a : Icc (0 : ℝ) J.horizon := ⟨H.horizon, H.horizon_nonneg, hp.horizon_le⟩
  let tR : Icc (0 : ℝ) (J.restrict a).horizon := ⟨t.1, t.2⟩
  let pR := cast_point (hp.presentation.symm.stageAt_eq t) p
  have hpR : HEq pR p := cast_point_heq (hp.presentation.symm.stageAt_eq t) p
  have hRq : HEq pR q := hpR.trans hpq.symm
  have hpres := isParabolicallyRmControlledBall_iff_of_samePresentation hp.presentation.symm t p pR hpR r
  constructor
  · intro hball
    exact hpres.mp (restricted_controlled_ball J a tR pR q hRq hball)
  · intro hball
    exact isParabolicallyRmControlledBall_of_restrict J a tR pR q hRq (hpres.mpr hball)

end DifferentialGeometry.RicciFlow.Surgery
