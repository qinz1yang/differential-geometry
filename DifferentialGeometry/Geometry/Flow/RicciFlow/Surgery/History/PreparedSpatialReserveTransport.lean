import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryParabolicBallPrefixTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialOwnThresholdDerivatives
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryShiftTransport

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

open private castPoint castPoint_heq ball_mem_iff_of_metric_heq traceIndexEquiv traceIndexEquiv_point_heq controlled_of_regular crossing_iff_of_translated_event from DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.AffineHistoryParabolicBall
open DifferentialGeometry.RicciFlow.Surgery (normSq_eq_of_metric_heq)
open DifferentialGeometry.RicciFlow.Surgery (event_samePresentation_of_prefix)
open private own_threshold_native_tail_stageMetric from
  DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialOwnThresholdDerivatives
open private regularCrossing_iff_of_samePresentation_heq controlled_ball_iff_of_prefix from
  DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryParabolicBallPrefixTransport

structure ReserveShiftedTracePresentation
    (K J : ObservedHistory.{u}) (c : ℝ) (offset : ℕ) where
  count_eq : J.eventCount = offset + K.eventCount
  time_eq : ∀ j : Fin (K.eventCount + 1),
    J.time ⟨offset + j.val, by have := j.isLt; omega⟩ = K.time j + c
  stage_eq : ∀ j : Fin (K.eventCount + 1),
    J.stage ⟨offset + j.val, by have := j.isLt; omega⟩ = K.stage j
  metric_heq : ∀ (j : Fin (K.eventCount + 1)) (s : ℝ), s ∈ K.stageDomain j →
    HEq (J.stageMetric ⟨offset + j.val, by have := j.isLt; omega⟩ (s + c))
      (K.stageMetric j s)
  crossing_iff : ∀ (i : Fin K.eventCount)
    {p : (K.stage i.castSucc).Carrier} {q : (K.stage i.succ).Carrier}
    {p' : (J.stage (⟨offset + i.val, by have := i.isLt; omega⟩ : Fin J.eventCount).castSucc).Carrier}
    {q' : (J.stage (⟨offset + i.val, by have := i.isLt; omega⟩ : Fin J.eventCount).succ).Carrier},
    HEq p' p → HEq q' q →
    ((J.event ⟨offset + i.val, by have := i.isLt; omega⟩).RegularCrossing p' q' ↔
      (K.event i).RegularCrossing p q)

namespace ReserveShiftedTracePresentation
variable {K J : ObservedHistory.{u}} {c : ℝ} {offset : ℕ}
  (A : ReserveShiftedTracePresentation K J c offset)

private def eventIndex (i : Fin K.eventCount) : Fin J.eventCount :=
  ⟨offset + i.val, by have := A.count_eq; have := i.isLt; omega⟩

def stageIndex (j : Fin (K.eventCount + 1)) : Fin (J.eventCount + 1) :=
  ⟨offset + j.val, by have := A.count_eq; omega⟩

@[simp] private theorem stageIndex_val (j : Fin (K.eventCount + 1)) :
    (A.stageIndex j).val = offset + j.val := rfl

theorem stageIndex_le_iff (j k : Fin (K.eventCount + 1)) :
    A.stageIndex j ≤ A.stageIndex k ↔ j ≤ k := by
  change offset + j.val ≤ offset + k.val ↔ j.val ≤ k.val
  omega

@[simp] private theorem stageIndex_castSucc (i : Fin K.eventCount) :
    A.stageIndex i.castSucc = (A.eventIndex i).castSucc := rfl

@[simp] private theorem stageIndex_succ (i : Fin K.eventCount) :
    A.stageIndex i.succ = (A.eventIndex i).succ := by
  apply Fin.ext
  change offset + (i.val + 1) = offset + i.val + 1
  omega

@[simp] private theorem stageIndex_last :
    A.stageIndex (Fin.last K.eventCount) = Fin.last J.eventCount := by
  apply Fin.ext
  exact A.count_eq.symm

private theorem stageIndex_time (j : Fin (K.eventCount + 1)) :
    J.time (A.stageIndex j) = K.time j + c := A.time_eq j

theorem stageIndex_stage (j : Fin (K.eventCount + 1)) :
    J.stage (A.stageIndex j) = K.stage j := A.stage_eq j

include A in
private theorem shift_nonneg : 0 ≤ c := by
  have h := J.time_nonneg (A.stageIndex 0)
  rw [A.stageIndex_time, K.time_zero, zero_add] at h
  exact h

def shiftTime (hhor : J.horizon = K.horizon + c)
    (t : Icc (0 : ℝ) K.horizon) : Icc (0 : ℝ) J.horizon :=
  ⟨(t : ℝ) + c, add_nonneg t.property.1 A.shift_nonneg, by
    rw [hhor]
    exact add_le_add t.property.2 (le_refl c)⟩

@[simp] private theorem shiftTime_val (hhor : J.horizon = K.horizon + c)
    (t : Icc (0 : ℝ) K.horizon) : (A.shiftTime hhor t : ℝ) = (t : ℝ) + c := rfl

theorem shiftTime_le_iff (hhor : J.horizon = K.horizon + c)
    (s t : Icc (0 : ℝ) K.horizon) : A.shiftTime hhor s ≤ A.shiftTime hhor t ↔ s ≤ t := by
  change (s : ℝ) + c ≤ (t : ℝ) + c ↔ (s : ℝ) ≤ (t : ℝ)
  constructor <;> intro h <;> linarith

theorem activeStage_shift_eq (hhor : J.horizon = K.horizon + c)
    (t : Icc (0 : ℝ) K.horizon) :
    J.activeStage (A.shiftTime hhor t) = A.stageIndex (K.activeStage t) := by
  apply J.activeStage_eq_of_maximal
  · rw [A.stageIndex_time]
    exact add_le_add (K.activeStage_time_le t) (le_refl c)
  · intro j hj
    by_cases ho : j.val < offset
    · change j.val ≤ offset + (K.activeStage t).val
      omega
    · let k : Fin (K.eventCount + 1) :=
        ⟨j.val - offset, by have := j.isLt; have := A.count_eq; omega⟩
      have he : A.stageIndex k = j := by
        apply Fin.ext
        change offset + (j.val - offset) = j.val
        omega
      have ht : K.time k ≤ (t : ℝ) := by
        rw [← he, A.stageIndex_time] at hj
        change K.time k + c ≤ (t : ℝ) + c at hj
        linarith
      rw [← he]
      exact (A.stageIndex_le_iff _ _).mpr (K.le_activeStage t k ht)

theorem stageAt_shift_eq (hhor : J.horizon = K.horizon + c)
    (t : Icc (0 : ℝ) K.horizon) :
    J.stageAt (A.shiftTime hhor t) = K.stageAt t := by
  change J.stage (J.activeStage (A.shiftTime hhor t)) =
    K.stage (K.activeStage t)
  rw [A.activeStage_shift_eq]
  exact A.stageIndex_stage _

theorem sliceMetric_shift_heq (hhor : J.horizon = K.horizon + c)
    (t : Icc (0 : ℝ) K.horizon) :
    HEq (J.stageMetric (J.activeStage (A.shiftTime hhor t)) (A.shiftTime hhor t))
      (K.stageMetric (K.activeStage t) t) := by
  rw [A.activeStage_shift_eq]
  exact A.metric_heq (K.activeStage t) t (K.activeStage_mem t)

private def sourceStage (j : Fin (J.eventCount + 1)) :
    Fin (K.eventCount + 1) :=
  ⟨j.val - offset, by have := j.isLt; have := A.count_eq; omega⟩

private theorem stageIndex_sourceStage (j : Fin (J.eventCount + 1)) (hj : offset ≤ j.val) :
    A.stageIndex (A.sourceStage j) = j := by
  apply Fin.ext
  change offset + (j.val - offset) = j.val
  omega

private theorem sourceStage_stageIndex (j : Fin (K.eventCount + 1)) :
    A.sourceStage (A.stageIndex j) = j := by
  apply Fin.ext
  change offset + j.val - offset = j.val
  omega

private def pushTracePoint {first last : Fin (K.eventCount + 1)} {hle : first ≤ last}
    {p : (K.stage last).Carrier} (B : BackwardPointTrace K first last hle p)
    (j : Fin (J.eventCount + 1)) (hf : A.stageIndex first ≤ j) (hl : j ≤ A.stageIndex last) :
    (J.stage j).Carrier := by
  have ho : offset ≤ j.val := by change offset + first.val ≤ j.val at hf; omega
  have hfirst : first ≤ A.sourceStage j := by
    change first.val ≤ j.val - offset
    change offset + first.val ≤ j.val at hf
    omega
  have hlast : A.sourceStage j ≤ last := by
    change j.val - offset ≤ last.val
    change j.val ≤ offset + last.val at hl
    omega
  exact castPoint
    ((congrArg J.stage (A.stageIndex_sourceStage j ho)).symm.trans
      (A.stageIndex_stage (A.sourceStage j))).symm
    (B.point (A.sourceStage j) hfirst hlast)

theorem pushTracePoint_heq {first last : Fin (K.eventCount + 1)} {hle : first ≤ last}
    {p : (K.stage last).Carrier} (B : BackwardPointTrace K first last hle p)
    (j : Fin (K.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last)
    (hf' : A.stageIndex first ≤ A.stageIndex j) (hl' : A.stageIndex j ≤ A.stageIndex last) :
    HEq (A.pushTracePoint B (A.stageIndex j) hf' hl') (B.point j hf hl) := by
  unfold pushTracePoint
  exact (castPoint_heq _ _).trans
    (DifferentialGeometry.RicciFlow.Surgery.Topology.backwardPointTrace_point_heq_of_index_eq B (A.sourceStage_stageIndex j) _ _ hf hl)

private def pushTrace {first last : Fin (K.eventCount + 1)} (hle : first ≤ last)
    {p : (K.stage last).Carrier} (B : BackwardPointTrace K first last hle p) :
    BackwardPointTrace J (A.stageIndex first) (A.stageIndex last)
      ((A.stageIndex_le_iff first last).mpr hle) (castPoint (A.stageIndex_stage last).symm p) where
  point := A.pushTracePoint B
  endpoint_eq := by
    apply eq_of_heq
    exact (A.pushTracePoint_heq B last hle le_rfl _ _).trans
      ((heq_of_eq B.endpoint_eq).trans (castPoint_heq _ _).symm)
  crossing i hf hl := by
    have ho : offset ≤ i.val := by change offset + first.val ≤ i.val at hf; omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin K.eventCount, A.eventIndex k = i := by
      refine ⟨⟨i.val - offset, by have := i.isLt; have := A.count_eq; omega⟩, ?_⟩
      apply Fin.ext
      change offset + (i.val - offset) = i.val
      omega
    have hkf : first ≤ k.castSucc := by
      change offset + first.val ≤ offset + k.val at hf
      change first.val ≤ k.val
      omega
    have hkl : k.succ ≤ last := by
      change offset + k.val + 1 ≤ offset + last.val at hl
      change k.val + 1 ≤ last.val
      omega
    apply (A.crossing_iff k ?_ ?_).mpr (B.crossing k hkf hkl)
    · exact A.pushTracePoint_heq B k.castSucc hkf (k.castSucc_lt_succ.le.trans hkl) _ _
    · exact A.pushTracePoint_heq B k.succ (hkf.trans k.castSucc_lt_succ.le) hkl _ _

private def pullTrace {first last : Fin (K.eventCount + 1)} (hle : first ≤ last)
    {p : (K.stage last).Carrier}
    (B : BackwardPointTrace J (A.stageIndex first) (A.stageIndex last)
      ((A.stageIndex_le_iff first last).mpr hle) (castPoint (A.stageIndex_stage last).symm p)) :
    BackwardPointTrace K first last hle p where
  point j hf hl := castPoint (A.stageIndex_stage j)
    (B.point (A.stageIndex j) ((A.stageIndex_le_iff _ _).mpr hf) ((A.stageIndex_le_iff _ _).mpr hl))
  endpoint_eq := by
    apply eq_of_heq
    exact (castPoint_heq _ _).trans
      ((heq_of_eq B.endpoint_eq).trans (castPoint_heq _ _))
  crossing i hf hl := by
    have hf' : A.stageIndex first ≤ (A.eventIndex i).castSucc :=
      (A.stageIndex_le_iff _ _).mpr hf
    have hl' : (A.eventIndex i).succ ≤ A.stageIndex last := by
      rw [← A.stageIndex_succ]
      exact (A.stageIndex_le_iff _ _).mpr hl
    apply (A.crossing_iff i ?_ ?_).mp (B.crossing (A.eventIndex i) hf' hl')
    · exact (castPoint_heq _ _).symm
    · exact (castPoint_heq _ _).symm

def traceEquiv (first last : Fin (K.eventCount + 1)) (hle : first ≤ last)
    (p : (K.stage last).Carrier) :
    BackwardPointTrace K first last hle p ≃
      BackwardPointTrace J (A.stageIndex first) (A.stageIndex last)
        ((A.stageIndex_le_iff first last).mpr hle)
      ((A.stageIndex_stage last).symm ▸ p : (J.stage (A.stageIndex last)).Carrier) where
  toFun := A.pushTrace hle
  invFun := A.pullTrace hle
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

private theorem traceEquiv_symm_point_heq {first last : Fin (K.eventCount + 1)} {hle : first ≤ last}
    {p : (K.stage last).Carrier}
    (B : BackwardPointTrace J (A.stageIndex first) (A.stageIndex last)
      ((A.stageIndex_le_iff first last).mpr hle) ((A.stageIndex_stage last).symm ▸ p))
    (j : Fin (K.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last) :
    HEq (((A.traceEquiv first last hle p).symm B).point j hf hl)
      (B.point (A.stageIndex j) ((A.stageIndex_le_iff _ _).mpr hf)
        ((A.stageIndex_le_iff _ _).mpr hl)) := castPoint_heq _ _

def timeTraceEquiv (hhor : J.horizon = K.horizon + c)
    (a t : Icc (0 : ℝ) K.horizon) (hat : a ≤ t) (p : (K.stageAt t).Carrier) :
    BackwardPointTrace K (K.activeStage a) (K.activeStage t)
      (K.activeStage_mono hat) p ≃
    BackwardPointTrace J (J.activeStage (A.shiftTime hhor a))
      (J.activeStage (A.shiftTime hhor t))
      (J.activeStage_mono ((A.shiftTime_le_iff hhor a t).mpr hat))
      ((A.stageAt_shift_eq hhor t).symm ▸ p : (J.stageAt (A.shiftTime hhor t)).Carrier) :=
  (A.traceEquiv _ _ (K.activeStage_mono hat) p).trans
    (traceIndexEquiv (A.activeStage_shift_eq hhor a) (A.activeStage_shift_eq hhor t) _ _ _ _
      ((castPoint_heq (A.stageAt_shift_eq hhor t).symm p).trans
        (castPoint_heq (A.stageIndex_stage (K.activeStage t)).symm p).symm))

end ReserveShiftedTracePresentation

end DifferentialGeometry.RicciFlow.Surgery
