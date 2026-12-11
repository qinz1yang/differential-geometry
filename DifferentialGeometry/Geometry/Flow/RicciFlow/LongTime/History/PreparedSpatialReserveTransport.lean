module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.ReserveTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.OwnThresholdDerivatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialQualityTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryShiftTransport
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.AffineHistoryParabolicBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryParabolicBallPrefixTransport
import all DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.OwnThresholdDerivatives

public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime.History
universe u

open DifferentialGeometry.RicciFlow.Surgery (castPoint castPoint_heq traceIndexEquiv traceIndexEquiv_point_heq controlled_of_regular crossing_iff_of_translated_event)
open DifferentialGeometry.RicciFlow.Surgery.Topology (curvature_normSq_eq_of_metric_heq)
open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial (event_samePresentation_of_prefix)
open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial (own_threshold_native_tail_stageMetric)
open DifferentialGeometry.RicciFlow.Surgery (regularCrossing_iff_of_samePresentation_heq)

namespace PreparedSpatial.ReserveShiftedTracePresentation
variable {K J : EventData.ObservedHistory.{u}} {c : ℝ} {offset : ℕ}
  (A : ReserveShiftedTracePresentation K J c offset)

private theorem traceEquiv_eq_backwardPointTraceShiftEquiv
    {first last : Fin (K.eventCount + 1)} {hle : first ≤ last}
    {p : (K.stage last).Carrier} :
    A.traceEquiv first last hle p =
      DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardPointTraceShiftEquiv
        A.count_eq A.stage_eq (fun i => A.crossing_iff i)
        first last hle p := by
  apply Equiv.ext
  intro B
  exact Subsingleton.elim _ _

private theorem timeTraceEquiv_eq_backwardPointTraceShiftTimeEquiv
    (hhor : J.horizon = K.horizon + c)
    (a t : Icc (0 : ℝ) K.horizon) (hat : a ≤ t) (p : (K.stageAt t).Carrier) :
    A.timeTraceEquiv hhor a t hat p =
      DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardPointTraceShiftTimeEquiv
        A.count_eq A.time_eq A.stage_eq (fun i => A.crossing_iff i)
        hhor a t hat p := by
  apply Equiv.ext
  intro B
  exact Subsingleton.elim _ _

private theorem traceEquiv_point_heq {first last : Fin (K.eventCount + 1)} {hle : first ≤ last}
    {p : (K.stage last).Carrier} (B : BackwardPointTrace K first last hle p)
    (j : Fin (K.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last) :
    HEq ((A.traceEquiv first last hle p B).point (A.stageIndex j)
      ((A.stageIndex_le_iff _ _).mpr hf) ((A.stageIndex_le_iff _ _).mpr hl))
      (B.point j hf hl) := by
  rw [A.traceEquiv_eq_backwardPointTraceShiftEquiv]
  exact
    DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardPointTraceShiftEquiv_point_heq
      A.count_eq A.stage_eq (fun i => A.crossing_iff i) B j hf hl

private theorem timeTraceEquiv_point_heq (hhor : J.horizon = K.horizon + c)
    {a t : Icc (0 : ℝ) K.horizon} {hat : a ≤ t} {p : (K.stageAt t).Carrier}
    (B : BackwardPointTrace K (K.activeStage a) (K.activeStage t)
      (K.activeStage_mono hat) p)
    (s : Icc (0 : ℝ) K.horizon) (has : a ≤ s) (hst : s ≤ t) :
    HEq ((A.timeTraceEquiv hhor a t hat p B).point
      (J.activeStage (A.shiftTime hhor s))
      (J.activeStage_mono ((A.shiftTime_le_iff hhor a s).mpr has))
      (J.activeStage_mono ((A.shiftTime_le_iff hhor s t).mpr hst)))
      (B.point (K.activeStage s)
        (K.activeStage_mono has) (K.activeStage_mono hst)) := by
  rw [A.timeTraceEquiv_eq_backwardPointTraceShiftTimeEquiv]
  exact
    DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardPointTraceShiftTimeEquiv_point_heq
      A.count_eq A.time_eq A.stage_eq (fun i => A.crossing_iff i) hhor B s has hst

private theorem timeTraceEquiv_controlled (hhor : J.horizon = K.horizon + c)
    {a t : Icc (0 : ℝ) K.horizon} {hat : a ≤ t} {p : (K.stageAt t).Carrier}
    (B : BackwardPointTrace K (K.activeStage a) (K.activeStage t)
      (K.activeStage_mono hat) p) (r : ℝ) (hB : B.isRmControlled (hat := hat) r) :
    (A.timeTraceEquiv hhor a t hat p B).isRmControlled
      (hat := (A.shiftTime_le_iff hhor a t).mpr hat) r := by
  rw [A.timeTraceEquiv_eq_backwardPointTraceShiftTimeEquiv]
  exact
    DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backwardPointTraceShiftTimeEquiv_isRmControlled
      A.count_eq A.time_eq A.stage_eq A.metric_heq (fun i => A.crossing_iff i) hhor B r hB

private theorem transport_ball (hhor : J.horizon = K.horizon + c)
    (t : Icc (0 : ℝ) K.horizon) (p : (K.stageAt t).Carrier) (r : ℝ)
    (hball : K.isParabolicallyRmControlledBall t p r) :
    J.isParabolicallyRmControlledBall (A.shiftTime hhor t)
      ((A.stageAt_shift_eq hhor t).symm ▸ p) r :=
  DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isParabolicallyRmControlledBall_shift
    A.count_eq A.time_eq A.stage_eq A.metric_heq (fun i => A.crossing_iff i) hhor t p r hball

end PreparedSpatial.ReserveShiftedTracePresentation

private theorem regularCrossing_iff_of_retained_event_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : RetainedCoreEvent P Q a s} {F : RetainedCoreEvent P' Q' a' s'}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s') (hE : HEq E F)
    {p : P.Carrier} {q : Q.Carrier} {p' : P'.Carrier} {q' : Q'.Carrier}
    (hp : HEq p p') (hq : HEq q q') :
    E.toMetricCutCapEvent.RegularCrossing p q ↔ F.toMetricCutCapEvent.RegularCrossing p' q' := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  cases eq_of_heq hp
  cases eq_of_heq hq
  rfl

private theorem own_native_tail_clock_stage
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {E B Bnext activation eta d εcut Dcut : ℝ} {mcut : ℕ}
    {L : PreparedSpatialState pBase C P g E B}
    {R : PreparedSpatialState pBase C P g B Bnext}
    (W : PreparedSpatial.PreparedSpatialStepRetention L R d eta εcut Dcut mcut)
    (hLR : PreparedSpatialSuccessor L R activation eta d)
    (hshift : R.shift = L.history.time (Fin.last L.history.eventCount))
    (hoffset : R.offset = L.history.eventCount)
    (hcount : R.history.eventCount = L.offset + W.oldNative.eventCount)
    (j : Fin (W.oldNative.eventCount + 1)) :
    let jR : Fin (R.history.eventCount + 1) :=
      ⟨L.offset + j.val, by have := j.isLt; omega⟩
    R.history.time jR = W.oldNative.time j + L.shift ∧
      R.history.stage jR = W.oldNative.stage j := by
  let jR : Fin (R.history.eventCount + 1) :=
    ⟨L.offset + j.val, by have := j.isLt; omega⟩
  by_cases hold : j.val < L.native.eventCount
  · let i : Fin L.native.eventCount := ⟨j.val, hold⟩
    let iOld := L.affine.eventIndex i
    let iFull := iOld.castLE hLR.count_le
    let iK := i.castLE W.oldNativeRawPrefix.count_le
    have hj : j = iK.castSucc := Fin.ext rfl
    have hjR : jR = iFull.castSucc := Fin.ext rfl
    have hPresent := event_samePresentation_of_prefix hLR.initial_prefix.1 hLR.count_le iOld
    have hAffStage := L.affine.stageIndex_stage i.castSucc
    rw [Surgery.AffineEventPrefix.stageIndex_castSucc] at hAffStage
    have hRawStage := W.oldNativeRawPrefix.stage_eq i.castSucc
    change W.oldNative.stage iK.castSucc = L.native.stage i.castSucc at hRawStage
    have hStage : R.history.stage jR = W.oldNative.stage j := by
      rw [hjR, hj]
      exact hPresent.incomingStage_eq.trans (hAffStage.trans hRawStage.symm)
    refine ⟨?_, hStage⟩
    have hAff := L.affine.stageIndex_time i.castSucc
    rw [Surgery.AffineEventPrefix.stageIndex_castSucc] at hAff
    have hRaw := W.oldNativeRawPrefix.time_eq i.castSucc
    change W.oldNative.time iK.castSucc = L.native.time i.castSucc at hRaw
    change R.history.time jR = W.oldNative.time j + L.shift
    rw [hjR]
    change R.history.toHistory.time iFull.castSucc = W.oldNative.time j + L.shift
    rw [hj, hPresent.leftTime_eq]
    change L.history.time iOld.castSucc = W.oldNative.time iK.castSucc + L.shift
    rw [hAff, ← hRaw]
  · let k : Fin (R.native.eventCount + 1) :=
      ⟨j.val - L.native.eventCount, by
        have := W.oldNativeAffine.count_eq
        have := j.isLt
        omega⟩
    have hk : W.oldNativeAffine.stageIndex k = j := by
      apply Fin.ext
      change L.native.eventCount + (j.val - L.native.eventCount) = j.val
      omega
    have hkR : R.affine.stageIndex k = jR := by
      apply Fin.ext
      change R.offset + (j.val - L.native.eventCount) = L.offset + j.val
      rw [hoffset]
      have := L.affine.count_eq
      simp only [Fin.val_last] at this
      omega
    have hba : R.shift = L.native.time (Fin.last L.native.eventCount) + L.shift := by
      rw [hshift]
      have h := L.affine.stageIndex_time (Fin.last L.native.eventCount)
      rw [L.affine.stageIndex_last] at h
      exact h
    refine ⟨?_, ?_⟩
    · change R.history.time jR = W.oldNative.time j + L.shift
      rw [← hkR, ← hk, R.affine.stageIndex_time, W.oldNativeAffine.stageIndex_time, hba]
      ring
    · change R.history.stage jR = W.oldNative.stage j
      rw [← hkR, ← hk]
      exact (R.affine.stageIndex_stage k).trans (W.oldNativeAffine.stageIndex_stage k).symm

private theorem own_native_tail_trace_presentation
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {E B Bnext activation eta d εcut Dcut : ℝ} {mcut : ℕ}
    {L : PreparedSpatialState pBase C P g E B}
    {R : PreparedSpatialState pBase C P g B Bnext}
    (W : PreparedSpatial.PreparedSpatialStepRetention L R d eta εcut Dcut mcut)
    (hLR : PreparedSpatialSuccessor L R activation eta d)
    (hshift : R.shift = L.history.time (Fin.last L.history.eventCount))
    (hoffset : R.offset = L.history.eventCount)
    : let K := W.oldNative
      ∃ hcount : R.history.eventCount = L.offset + K.eventCount,
        let liftStage : Fin (K.eventCount + 1) → Fin (R.history.eventCount + 1) :=
          fun j => ⟨L.offset + j.val, by have hj := j.isLt; omega⟩
        let liftEvent : Fin K.eventCount → Fin R.history.eventCount :=
          fun i => ⟨L.offset + i.val, by have hi := i.isLt; omega⟩
        (∀ j : Fin (K.eventCount + 1),
          R.history.time (liftStage j) = K.time j + L.shift ∧
          R.history.stage (liftStage j) = K.stage j ∧
          ∀ s : ℝ, s ∈ K.toHistory.stageDomain j →
            HEq (R.history.toHistory.stageMetric (liftStage j) (s + L.shift))
              (K.toHistory.stageMetric j s)) ∧
        ∀ (i : Fin K.eventCount)
          (p : (K.stage i.castSucc).Carrier) (q : (K.stage i.succ).Carrier)
          (p' : (R.history.stage (liftEvent i).castSucc).Carrier)
          (q' : (R.history.stage (liftEvent i).succ).Carrier),
          HEq p' p → HEq q' q →
          ((R.history.toHistory.event (liftEvent i)).RegularCrossing p' q' ↔
            (K.toHistory.event i).RegularCrossing p q) := by
  have hcount : R.history.eventCount = L.offset + W.oldNative.eventCount := by
    have hR := R.affine.count_eq
    have hL := L.affine.count_eq
    have hK := W.oldNativeAffine.count_eq
    rw [hoffset] at hR
    simp only [Fin.val_last] at hR hL hK
    omega
  let liftStage : Fin (W.oldNative.eventCount + 1) → Fin (R.history.eventCount + 1) :=
    fun j => ⟨L.offset + j.val, by have := j.isLt; omega⟩
  let liftEvent : Fin W.oldNative.eventCount → Fin R.history.eventCount :=
    fun i => ⟨L.offset + i.val, by have := i.isLt; omega⟩
  have hStageTime (j : Fin (W.oldNative.eventCount + 1)) :
      R.history.time (liftStage j) = W.oldNative.time j + L.shift ∧
      R.history.stage (liftStage j) = W.oldNative.stage j :=
    own_native_tail_clock_stage W hLR hshift hoffset hcount j
  have hba : R.shift = L.native.time (Fin.last L.native.eventCount) + L.shift := by
    rw [hshift]
    have h := L.affine.stageIndex_time (Fin.last L.native.eventCount)
    rw [L.affine.stageIndex_last] at h
    exact h
  refine ⟨hcount, ?_, ?_⟩
  · intro j
    refine ⟨(hStageTime j).1, (hStageTime j).2, ?_⟩
    intro s hs
    cases j using Fin.lastCases with
    | last =>
      have hj : liftStage (Fin.last W.oldNative.eventCount) = Fin.last R.history.eventCount :=
        Fin.ext hcount.symm
      have hR := R.finalMetric_heq (s - L.native.time (Fin.last L.native.eventCount))
      have hK := W.oldNative_finalMetric (s - L.native.time (Fin.last L.native.eventCount))
      have hclock : s - L.native.time (Fin.last L.native.eventCount) + R.shift =
          s + L.shift := by rw [hba]; ring
      rw [hclock] at hR
      rw [sub_add_cancel] at hK
      change HEq (R.history.toHistory.stageMetric (liftStage (Fin.last W.oldNative.eventCount))
        (s + L.shift)) (W.oldNative.toHistory.stageMetric (Fin.last W.oldNative.eventCount) s)
      rw [hj]
      exact hR.trans hK.symm
    | cast i =>
      have hj : liftStage i.castSucc = (liftEvent i).castSucc := rfl
      have hsucc : liftStage i.succ = (liftEvent i).succ := Fin.ext rfl
      have hdom : s + L.shift ∈ Ico (R.history.time (liftStage i.castSucc))
          (R.history.toHistory.stageEndTime (liftStage i.castSucc)) := by
        simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc, Set.mem_Ico] at hs
        rw [hj, R.history.toHistory.stageEndTime_castSucc, ← hsucc]
        rw [← hj, (hStageTime i.castSucc).1]
        change s + L.shift ∈ Ico (W.oldNative.time i.castSucc + L.shift)
          (R.history.time (liftStage i.succ))
        rw [(hStageTime i.succ).1]
        exact ⟨add_le_add hs.1 le_rfl, add_lt_add_of_lt_of_le hs.2 le_rfl⟩
      obtain ⟨k, _, htime, _, hmetric⟩ := own_threshold_native_tail_stageMetric
        W hLR hshift hoffset (liftStage i.castSucc) (by change L.offset ≤ L.offset + i.val; omega)
      have hk : k = i.castSucc := W.oldNative.time_strictMono.injective (by
        have ht := (hStageTime i.castSucc).1
        linarith)
      subst k
      simpa only [add_sub_cancel_right] using hmetric (s + L.shift) hdom
  · intro i
    by_cases hold : i.val < L.native.eventCount
    · obtain ⟨k, rfl⟩ : ∃ k : Fin L.native.eventCount,
          k.castLE W.oldNativeRawPrefix.count_le = i :=
        ⟨⟨i.val, hold⟩, Fin.ext rfl⟩
      let iOld := L.affine.eventIndex k
      let iFull := iOld.castLE hLR.count_le
      have hindex : liftEvent (k.castLE W.oldNativeRawPrefix.count_le) = iFull := Fin.ext rfl
      suffices hgen : ∀ e : Fin R.history.eventCount, e = iFull →
          ∀ (p : (W.oldNative.stage (k.castLE W.oldNativeRawPrefix.count_le).castSucc).Carrier)
            (q : (W.oldNative.stage (k.castLE W.oldNativeRawPrefix.count_le).succ).Carrier)
            (p' : (R.history.stage e.castSucc).Carrier)
            (q' : (R.history.stage e.succ).Carrier), HEq p' p → HEq q' q →
            ((R.history.toHistory.event e).RegularCrossing p' q' ↔
              (W.oldNative.toHistory.event
                (k.castLE W.oldNativeRawPrefix.count_le)).RegularCrossing p q) by
        exact hgen _ hindex
      intro e he p q p' q' hp hq
      subst he
      have hP := W.oldNativeRawPrefix.stage_eq k.castSucc
      have hQ := W.oldNativeRawPrefix.stage_eq k.succ
      let pN := castPoint hP p
      let qN := castPoint hQ q
      have hpN : HEq pN p := castPoint_heq hP p
      have hqN : HEq qN q := castPoint_heq hQ q
      have hAP := L.affine.stageIndex_stage k.castSucc
      have hAQ := L.affine.stageIndex_stage k.succ
      rw [Surgery.AffineEventPrefix.stageIndex_castSucc] at hAP
      rw [Surgery.AffineEventPrefix.stageIndex_succ] at hAQ
      let pL := castPoint hAP.symm pN
      let qL := castPoint hAQ.symm qN
      have hpL : HEq pL pN := castPoint_heq hAP.symm pN
      have hqL : HEq qL qN := castPoint_heq hAQ.symm qN
      have hPresent := event_samePresentation_of_prefix hLR.initial_prefix.1 hLR.count_le iOld
      have hFirst := regularCrossing_iff_of_samePresentation_heq hPresent
        (hp.trans (hpL.trans hpN).symm) (hq.trans (hqL.trans hqN).symm)
      have hSecond := crossing_iff_of_translated_event (L.native.coreEvent k) L.shift
        hAP hAQ (L.affine.stageIndex_time k.castSucc)
        (L.affine.stageIndex_time k.succ)
        (L.affine.event_heq k) hpL hqL
      have hThird := regularCrossing_iff_of_retained_event_heq hP hQ
        (W.oldNativeRawPrefix.time_eq k.castSucc) (W.oldNativeRawPrefix.time_eq k.succ)
        (W.oldNativeRawPrefix.event_heq k) hpN.symm hqN.symm
      exact hFirst.trans (hSecond.trans hThird.symm)
    · obtain ⟨k, rfl⟩ : ∃ k : Fin R.native.eventCount, W.oldNativeAffine.eventIndex k = i := by
        refine ⟨⟨i.val - L.native.eventCount, by
          have := W.oldNativeAffine.count_eq
          have := i.isLt
          omega⟩, ?_⟩
        apply Fin.ext
        change L.native.eventCount + (i.val - L.native.eventCount) = i.val
        omega
      have hindex : liftEvent (W.oldNativeAffine.eventIndex k) = R.affine.eventIndex k := by
        apply Fin.ext
        change L.offset + (L.native.eventCount + k.val) = R.offset + k.val
        rw [hoffset]
        have := L.affine.count_eq
        simp only [Fin.val_last] at this
        omega
      suffices hgen : ∀ e : Fin R.history.eventCount, e = R.affine.eventIndex k →
          ∀ (p : (W.oldNative.stage (W.oldNativeAffine.eventIndex k).castSucc).Carrier)
            (q : (W.oldNative.stage (W.oldNativeAffine.eventIndex k).succ).Carrier)
            (p' : (R.history.stage e.castSucc).Carrier)
            (q' : (R.history.stage e.succ).Carrier), HEq p' p → HEq q' q →
            ((R.history.toHistory.event e).RegularCrossing p' q' ↔
              (W.oldNative.toHistory.event (W.oldNativeAffine.eventIndex k)).RegularCrossing p q) by
        exact hgen _ hindex
      intro e he p q p' q' hp hq
      subst he
      have hP := W.oldNativeAffine.stageIndex_stage k.castSucc
      have hQ := W.oldNativeAffine.stageIndex_stage k.succ
      rw [Surgery.AffineEventPrefix.stageIndex_castSucc] at hP
      rw [Surgery.AffineEventPrefix.stageIndex_succ] at hQ
      let pN := castPoint hP p
      let qN := castPoint hQ q
      have hpN : HEq pN p := castPoint_heq hP p
      have hqN : HEq qN q := castPoint_heq hQ q
      have hOld := crossing_iff_of_translated_event (R.native.coreEvent k)
        (L.native.time (Fin.last L.native.eventCount)) hP hQ
        (W.oldNativeAffine.stageIndex_time k.castSucc)
        (W.oldNativeAffine.stageIndex_time k.succ)
        (W.oldNativeAffine.event_heq k) hpN.symm hqN.symm
      have hNew := crossing_iff_of_translated_event (R.native.coreEvent k) R.shift
        (R.affine.stageIndex_stage k.castSucc)
        (R.affine.stageIndex_stage k.succ)
        (R.affine.stageIndex_time k.castSucc)
        (R.affine.stageIndex_time k.succ)
        (R.affine.event_heq k) (hp.trans hpN.symm) (hq.trans hqN.symm)
      exact hNew.trans hOld.symm

theorem PreparedSpatial.PreparedSpatialStepRetention.full_native_query_transport
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {E B Bnext activation eta d εcut Dcut : ℝ} {mcut : ℕ}
    {L : PreparedSpatialState pBase C P g E B}
    {R : PreparedSpatialState pBase C P g B Bnext}
    (W : PreparedSpatialStepRetention L R d eta εcut Dcut mcut)
    (hLR : PreparedSpatialSuccessor L R activation eta d)
    (hshift : R.shift = L.history.time (Fin.last L.history.eventCount))
    (hoffset : R.offset = L.history.eventCount)
    (τ : Icc (0 : ℝ) W.oldNative.horizon)
    (T : Icc (0 : ℝ) R.history.horizon) (hclock : (T : ℝ) = (τ : ℝ) + L.shift) :
    R.history.toHistory.stageAt T = W.oldNative.toHistory.stageAt τ ∧
    HEq (R.history.toHistory.stageMetric (R.history.toHistory.activeStage T) T)
      (W.oldNative.toHistory.stageMetric (W.oldNative.toHistory.activeStage τ) τ) ∧
    ∀ (x : (R.history.toHistory.stageAt T).Carrier)
      (y : (W.oldNative.toHistory.stageAt τ).Carrier), HEq x y →
      ∀ r : ℝ, W.oldNative.toHistory.isParabolicallyRmControlledBall τ y r →
        R.history.toHistory.isParabolicallyRmControlledBall T x r := by
  obtain ⟨hcount, hdata, hcross⟩ := own_native_tail_trace_presentation W hLR hshift hoffset
  let A : ReserveShiftedTracePresentation W.oldNative.toHistory R.history.toHistory
      L.shift L.offset :=
    { count_eq := hcount
      time_eq := fun j => (hdata j).1
      stage_eq := fun j => (hdata j).2.1
      metric_heq := fun j s hs => (hdata j).2.2 s hs
      crossing_iff := fun i _ _ _ _ hp hq => hcross i _ _ _ _ hp hq }
  have hhor : R.history.horizon = W.oldNative.horizon + L.shift := by
    rw [R.horizon_eq, W.oldNative_horizon]
    ring
  have hT : A.shiftTime hhor τ = T := Subtype.ext hclock.symm
  subst hT
  have hstage : R.history.toHistory.stageAt (A.shiftTime hhor τ) =
      W.oldNative.toHistory.stageAt τ := A.stageAt_shift_eq hhor τ
  have hmetric : HEq
      (R.history.toHistory.stageMetric
        (R.history.toHistory.activeStage (A.shiftTime hhor τ)) (A.shiftTime hhor τ))
      (W.oldNative.toHistory.stageMetric (W.oldNative.toHistory.activeStage τ) τ) :=
    A.sliceMetric_shift_heq hhor τ
  refine ⟨hstage, hmetric, ?_⟩
  intro x y hxy r hball
  have hb : R.history.toHistory.isParabolicallyRmControlledBall (A.shiftTime hhor τ)
      (castPoint hstage.symm y) r := A.transport_ball hhor τ y r hball
  have he : castPoint hstage.symm y = x :=
    eq_of_heq ((castPoint_heq hstage.symm y).trans hxy.symm)
  rwa [he] at hb

theorem PreparedSpatialChain.native_query_transport_to_observation
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower)
    (j : ℕ) {εcut Dcut : ℝ} {mcut : ℕ}
    (W : PreparedSpatial.PreparedSpatialStepRetention (S.state j) (S.state (j + 1))
      (S.accuracy j) (1 / ((j : ℝ) + 2)) εcut Dcut mcut)
    (hshift : (S.state (j + 1)).shift =
      (S.state j).history.time (Fin.last (S.state j).history.eventCount))
    (hoffset : (S.state (j + 1)).offset = (S.state j).history.eventCount)
    (U : ℝ) (hU : 0 ≤ U)
    (T : Icc (0 : ℝ) (F.observation.observe U hU).horizon)
    (τ : Icc (0 : ℝ) W.oldNative.horizon)
    (hclock : (T : ℝ) = (τ : ℝ) + (S.state j).shift)
    : let H := F.observation.observe U hU
      H.stageAt T = W.oldNative.toHistory.stageAt τ ∧
      HEq (H.stageMetric (H.activeStage T) T)
        (W.oldNative.toHistory.stageMetric (W.oldNative.toHistory.activeStage τ) τ) ∧
      ∀ (x : (H.stageAt T).Carrier)
        (y : (W.oldNative.toHistory.stageAt τ).Carrier), HEq x y →
        ∀ r : ℝ, W.oldNative.toHistory.isParabolicallyRmControlledBall τ y r →
          H.isParabolicallyRmControlledBall T x r := by
  let K := W.oldNative
  let R := S.state (j + 1)
  let H := F.observation.observe U hU
  let N := max j (Nat.ceil U)
  let D := (S.state (N + 1)).history.toHistory
  have hjN : j ≤ N := le_max_left _ _
  have hUN : U ≤ (N : ℝ) := (Nat.le_ceil U).trans (by
    exact_mod_cast (le_max_right j (Nat.ceil U)))
  have hpR : R.history.toHistory.IsPrefixOf D :=
    history_isPrefixOf_of_le S (j + 1) (N + 1) (Nat.succ_le_succ hjN)
  have hUD : U ≤ D.horizon := hUN.trans (by
    change (N : ℝ) ≤ (S.state (N + 1)).history.horizon
    rw [(S.state (N + 1)).horizon_eq]
    exact (DifferentialGeometry.Analysis.Calculus.nat_lt_three_pow N).le)
  let a : Icc (0 : ℝ) D.horizon := S.observationTime N
  let u : Icc (0 : ℝ) (D.restrict a).horizon := ⟨U, hU, hUN⟩
  have hhistory : F.observation.history N = D.restrict a := by
    change (F.tower.history N).toHistory = _
    rw [hTower]
    rfl
  have hIndex : H.SamePresentation ((D.restrict a).restrict u) := by
    have h := F.observation.observe_eq_atIndex N U hU hUN
    change H.SamePresentation ((F.observation.history N).restrict _) at h
    have gen : ∀ (X : EventData.ObservedHistory.{u}) (_ : F.observation.history N = X)
        (z : Icc (0 : ℝ) (F.observation.history N).horizon) (z' : Icc (0 : ℝ) X.horizon),
        H.SamePresentation ((F.observation.history N).restrict z) → (z : ℝ) = z' →
        H.SamePresentation (X.restrict z') := by
      intro X hX z z' hh hz
      subst hX
      have hzz : z = z' := Subtype.ext hz
      subst hzz
      exact hh
    exact gen _ hhistory _ u h rfl
  have hpH : H.IsPrefixOf D := by
    refine ⟨hUD, ?_⟩
    exact (hIndex.trans (D.restrict_restrict a u)).symm
  let tR : Icc (0 : ℝ) R.history.horizon := ⟨T, T.property.1, by
    have ht := τ.property.2
    replace ht := ht.trans_eq W.oldNative_horizon
    change (T : ℝ) ≤ (S.state (j + 1)).history.horizon
    rw [(S.state (j + 1)).horizon_eq]
    change (T : ℝ) ≤ (3 : ℝ) ^ j
    linarith [hclock]⟩
  have hW := W.full_native_query_transport (S.successor j) hshift hoffset τ tR hclock
  have hRD := hpR.stageAt_eq tR
  have hHD := hpH.stageAt_eq T
  have hstage : H.stageAt T = K.toHistory.stageAt τ :=
    hHD.trans (hRD.symm.trans hW.1)
  have hmetric : HEq (H.stageMetric (H.activeStage T) T)
      (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) :=
    (hpH.sliceMetric_heq T).trans ((hpR.sliceMetric_heq tR).symm.trans hW.2.1)
  refine ⟨hstage, hmetric, ?_⟩
  intro x y hxy r hball
  let xR := castPoint hW.1.symm y
  have hxR : HEq xR y := castPoint_heq hW.1.symm y
  have hballR := hW.2.2 xR y hxR r hball
  let xD := castPoint hRD xR
  have hxD : HEq xD xR := castPoint_heq hRD xR
  have hballD := (Surgery.isParabolicallyRmControlledBall_iff_of_isPrefixOf hpR tR xR xD hxD r).mpr hballR
  exact (Surgery.isParabolicallyRmControlledBall_iff_of_isPrefixOf hpH T x xD
    (hxD.trans (hxR.trans hxy.symm)) r).mp hballD

end DifferentialGeometry.RicciFlow.LongTime.History
