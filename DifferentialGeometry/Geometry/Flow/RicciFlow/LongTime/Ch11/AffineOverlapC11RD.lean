import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.NativeCanonicalReceiverC11RD
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.EventTimeTranslation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTimeTranslation

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private def affIdx_C11RD {K J : RetainedCoreHistory.{u}} {offset : ℕ}
    (hcount : J.eventCount = offset + K.eventCount) (j : Fin (K.eventCount + 1)) :
    Fin (J.eventCount + 1) :=
  ⟨offset + j.val, by have := j.isLt; omega⟩

private theorem affIdx_le_iff_C11RD {K J : RetainedCoreHistory.{u}} {offset : ℕ}
    (hcount : J.eventCount = offset + K.eventCount) {j k : Fin (K.eventCount + 1)} :
    affIdx_C11RD hcount j ≤ affIdx_C11RD hcount k ↔ j ≤ k := by
  change offset + j.val ≤ offset + k.val ↔ j.val ≤ k.val
  omega

private theorem retained_event_incoming_heq_C11RD
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    {E : RetainedCoreEvent P Q a s} {E' : RetainedCoreEvent P' Q' a' s'}
    (hE : HEq E E') (t : ℝ) :
    HEq (E.incoming.flow.base.metric t) (E'.incoming.flow.base.metric t) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact HEq.rfl

private theorem aff_shift_nonneg_C11RD {K J : RetainedCoreHistory.{u}} {c : ℝ} {offset : ℕ}
    (hcount : J.eventCount = offset + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1),
      J.toHistory.time (affIdx_C11RD hcount j) = K.toHistory.time j + c) :
    0 ≤ c := by
  have h := J.toHistory.time_nonneg (affIdx_C11RD hcount 0)
  rw [htime, K.toHistory.time_zero, zero_add] at h
  exact h

private theorem aff_activeStage_C11RD {K J : RetainedCoreHistory.{u}} {c : ℝ} {offset : ℕ}
    (hcount : J.eventCount = offset + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1),
      J.toHistory.time (affIdx_C11RD hcount j) = K.toHistory.time j + c)
    (t : Icc (0 : ℝ) K.horizon) (tJ : Icc (0 : ℝ) J.horizon) (htJ : (tJ : ℝ) = (t : ℝ) + c) :
    J.toHistory.activeStage tJ = affIdx_C11RD hcount (K.toHistory.activeStage t) := by
  apply J.toHistory.activeStage_eq_of_maximal
  · rw [htime, htJ]
    exact add_le_add (K.toHistory.activeStage_time_le t) (le_refl c)
  · intro j hj
    by_cases ho : j.val < offset
    · change j.val ≤ offset + (K.toHistory.activeStage t).val
      omega
    · have hc' : J.toHistory.eventCount = offset + K.eventCount := hcount
      let k : Fin (K.eventCount + 1) :=
        ⟨j.val - offset, by have := j.isLt; omega⟩
      have he : affIdx_C11RD hcount k = j := by
        apply Fin.ext
        change offset + (j.val - offset) = j.val
        omega
      have ht : K.toHistory.time k ≤ (t : ℝ) := by
        rw [← he, htime, htJ] at hj
        linarith
      rw [← he]
      exact (affIdx_le_iff_C11RD hcount).mpr (K.toHistory.le_activeStage t k ht)

private theorem aff_stageMetric_C11RD {K J : RetainedCoreHistory.{u}} {c : ℝ} {offset : ℕ}
    (hcount : J.eventCount = offset + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1),
      J.toHistory.time (affIdx_C11RD hcount j) = K.toHistory.time j + c)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (affIdx_C11RD hcount j) = K.stage j)
    (hevent : ∀ i : Fin K.eventCount,
      HEq (J.coreEvent ⟨offset + i.val, by have := i.isLt; omega⟩)
        (DifferentialGeometry.RicciFlow.Surgery.translate_retained_event (K.coreEvent i) c))
    (hfinal : ∀ t : ℝ,
      HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + c))
        (K.toHistory.stageMetric (Fin.last K.eventCount) t))
    (j : Fin (K.eventCount + 1)) (t : ℝ) :
    HEq (J.toHistory.stageMetric (affIdx_C11RD hcount j) (t + c))
      (K.toHistory.stageMetric j t) := by
  cases j using Fin.lastCases with
  | last =>
    have hl : affIdx_C11RD hcount (Fin.last K.eventCount) = Fin.last J.eventCount := by
      apply Fin.ext
      change offset + K.eventCount = J.eventCount
      omega
    rw [hl]
    exact hfinal t
  | cast i =>
    have hc : affIdx_C11RD hcount i.castSucc =
        (⟨offset + i.val, by have := i.isLt; omega⟩ : Fin J.eventCount).castSucc := rfl
    rw [hc, ObservedHistory.stageMetric_castSucc_apply, ObservedHistory.stageMetric_castSucc_apply]
    have hs : affIdx_C11RD hcount i.succ =
        (⟨offset + i.val, by have := i.isLt; omega⟩ : Fin J.eventCount).succ := by
      apply Fin.ext
      change offset + (i.val + 1) = offset + i.val + 1
      omega
    have hmetric := retained_event_incoming_heq_C11RD
      (hstage i.castSucc) (by simpa only [hs] using hstage i.succ) (htime i.castSucc)
      (by simpa only [hs] using htime i.succ) (hevent i) (t + c)
    have key : HEq
        ((J.coreEvent ⟨offset + i.val, by have := i.isLt; omega⟩).incoming.flow.base.metric
          (t + c))
        ((K.coreEvent i).incoming.flow.base.metric t) := by
      have h2 := hmetric.trans
        (heq_of_eq ((K.coreEvent i).incoming.timeTranslate_metric c (t + c)))
      rwa [add_sub_cancel_right] at h2
    exact key

theorem affine_overlap_C11RD {K J : RetainedCoreHistory.{u}} {c : ℝ} {offset : ℕ}
    (count : J.eventCount = offset + K.eventCount)
    (time : ∀ j : Fin (K.eventCount + 1),
      J.time ⟨offset + j.val, by omega⟩ = K.time j + c)
    (stage : ∀ j : Fin (K.eventCount + 1),
      J.stage ⟨offset + j.val, by omega⟩ = K.stage j)
    (event : ∀ i : Fin K.eventCount,
      HEq (J.coreEvent ⟨offset + i.val, by omega⟩)
        (DifferentialGeometry.RicciFlow.Surgery.translate_retained_event (K.coreEvent i) c))
    (final : ∀ t : ℝ,
      HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + c))
        (K.toHistory.stageMetric (Fin.last K.eventCount) t))
    (t : Icc (0 : ℝ) K.horizon) (tJ : Icc (0 : ℝ) J.horizon) (htJ : (tJ : ℝ) = (t : ℝ) + c) :
    J.toHistory.stageAt tJ = K.toHistory.stageAt t ∧
      HEq (J.toHistory.stageMetric (J.toHistory.activeStage tJ) tJ)
        (K.toHistory.stageMetric (K.toHistory.activeStage t) t) := by
  refine ⟨?_, ?_⟩
  · change J.stage (J.toHistory.activeStage tJ) = K.stage (K.toHistory.activeStage t)
    rw [aff_activeStage_C11RD count time t tJ htJ]
    exact stage _
  · rw [aff_activeStage_C11RD count time t tJ htJ, htJ]
    exact aff_stageMetric_C11RD count time stage event final _ _

theorem hshift_of_affine_C11RD {L Kplus J : RetainedCoreHistory.{u}} {a b : ℝ} {oK oJ : ℕ}
    (countK : Kplus.eventCount = oK + L.eventCount)
    (timeK : ∀ j : Fin (L.eventCount + 1),
      Kplus.time ⟨oK + j.val, by omega⟩ = L.time j + a)
    (stageK : ∀ j : Fin (L.eventCount + 1),
      Kplus.stage ⟨oK + j.val, by omega⟩ = L.stage j)
    (eventK : ∀ i : Fin L.eventCount,
      HEq (Kplus.coreEvent ⟨oK + i.val, by omega⟩)
        (DifferentialGeometry.RicciFlow.Surgery.translate_retained_event (L.coreEvent i) a))
    (finalK : ∀ t : ℝ,
      HEq (Kplus.toHistory.stageMetric (Fin.last Kplus.eventCount) (t + a))
        (L.toHistory.stageMetric (Fin.last L.eventCount) t))
    (countJ : J.eventCount = oJ + L.eventCount)
    (timeJ : ∀ j : Fin (L.eventCount + 1),
      J.time ⟨oJ + j.val, by omega⟩ = L.time j + b)
    (stageJ : ∀ j : Fin (L.eventCount + 1),
      J.stage ⟨oJ + j.val, by omega⟩ = L.stage j)
    (eventJ : ∀ i : Fin L.eventCount,
      HEq (J.coreEvent ⟨oJ + i.val, by omega⟩)
        (DifferentialGeometry.RicciFlow.Surgery.translate_retained_event (L.coreEvent i) b))
    (finalJ : ∀ t : ℝ,
      HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + b))
        (L.toHistory.stageMetric (Fin.last L.eventCount) t))
    (hKhor : Kplus.horizon = L.horizon + a) (hJhor : J.horizon = L.horizon + b) :
    ∀ T : Icc (0 : ℝ) J.horizon, (T : ℝ) < J.horizon →
      ∀ t : Icc (0 : ℝ) (J.restrict T).toHistory.horizon, b ≤ (t : ℝ) →
        ∃ tK : Icc (0 : ℝ) Kplus.horizon, (tK : ℝ) < Kplus.horizon ∧
          (J.restrict T).toHistory.stageAt t = Kplus.toHistory.stageAt tK ∧
          HEq ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
            (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage tK) tK) := by
  intro T hT t hbt
  have ha : 0 ≤ a := aff_shift_nonneg_C11RD countK timeK
  have htT : (t : ℝ) ≤ (T : ℝ) := t.2.2
  have htJ : (t : ℝ) ≤ J.horizon := htT.trans T.2.2
  have htJ' : (t : ℝ) ≤ L.horizon + b := hJhor ▸ htJ
  let s : Icc (0 : ℝ) L.horizon := ⟨(t : ℝ) - b, sub_nonneg.mpr hbt, by linarith⟩
  let tJ : Icc (0 : ℝ) J.horizon := ⟨t, t.2.1, htJ⟩
  let tK : Icc (0 : ℝ) Kplus.horizon :=
    ⟨(t : ℝ) - b + a, by have := s.2.1; change 0 ≤ (t : ℝ) - b at this; linarith, by
      rw [hKhor]
      have := s.2.2
      change (t : ℝ) - b ≤ L.horizon at this
      linarith⟩
  have hJ := affine_overlap_C11RD countJ timeJ stageJ eventJ finalJ s tJ
    (by change (t : ℝ) = (t : ℝ) - b + b; ring)
  have hK := affine_overlap_C11RD countK timeK stageK eventK finalK s tK rfl
  refine ⟨tK, ?_, ?_, ?_⟩
  · have hlt : (t : ℝ) < J.horizon := htT.trans_lt hT
    have hlt' : (t : ℝ) < L.horizon + b := hJhor ▸ hlt
    change (t : ℝ) - b + a < Kplus.horizon
    rw [hKhor]
    linarith
  · exact (J.toHistory.restrict_stageAt T t).trans (hJ.1.trans hK.1.symm)
  · exact (J.toHistory.restrict_sliceMetric T t).trans (hJ.2.trans hK.2.symm)

theorem closed_of_affine_slabs_C11RD {L Kplus J : RetainedCoreHistory.{u}} {a b : ℝ}
    {oK oJ : ℕ}
    (countK : Kplus.eventCount = oK + L.eventCount)
    (timeK : ∀ j : Fin (L.eventCount + 1),
      Kplus.time ⟨oK + j.val, by omega⟩ = L.time j + a)
    (stageK : ∀ j : Fin (L.eventCount + 1),
      Kplus.stage ⟨oK + j.val, by omega⟩ = L.stage j)
    (eventK : ∀ i : Fin L.eventCount,
      HEq (Kplus.coreEvent ⟨oK + i.val, by omega⟩)
        (DifferentialGeometry.RicciFlow.Surgery.translate_retained_event (L.coreEvent i) a))
    (finalK : ∀ t : ℝ,
      HEq (Kplus.toHistory.stageMetric (Fin.last Kplus.eventCount) (t + a))
        (L.toHistory.stageMetric (Fin.last L.eventCount) t))
    (countJ : J.eventCount = oJ + L.eventCount)
    (timeJ : ∀ j : Fin (L.eventCount + 1),
      J.time ⟨oJ + j.val, by omega⟩ = L.time j + b)
    (stageJ : ∀ j : Fin (L.eventCount + 1),
      J.stage ⟨oJ + j.val, by omega⟩ = L.stage j)
    (eventJ : ∀ i : Fin L.eventCount,
      HEq (J.coreEvent ⟨oJ + i.val, by omega⟩)
        (DifferentialGeometry.RicciFlow.Surgery.translate_retained_event (L.coreEvent i) b))
    (finalJ : ∀ t : ℝ,
      HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + b))
        (L.toHistory.stageMetric (Fin.last L.eventCount) t))
    (hKhor : Kplus.horizon = L.horizon + a) (hJhor : J.horizon = L.horizon + b)
    {ε C1s C2s Cbirth Cgrad qs Qbirth Qzero Qall : ℝ} (hqs : qs ≤ Qbirth)
    (hQall : Qall = max Qbirth Qzero)
    (hzero : ∀ y : (Kplus.stage 0).Carrier, metricScalarAt (Kplus.initialMetric 0) y < Qzero)
    (hBirth : ∀ tK : Icc (0 : ℝ) Kplus.horizon, (tK : ℝ) < Kplus.horizon →
      Kplus.time (Kplus.toHistory.activeStage tK) = (tK : ℝ) →
      Kplus.toHistory.activeStage tK ≠ 0 →
      ∀ y : (Kplus.toHistory.stageAt tK).Carrier,
        Qbirth < metricScalarAt (Kplus.initialMetric (Kplus.toHistory.activeStage tK)) y →
        ∃ W : SpatialCanonicalWitness (Kplus.initialMetric (Kplus.toHistory.activeStage tK))
          ε Cbirth (max Cbirth Cgrad) y, W.capTubeHasNeckChart ε)
    (hev : ∀ j : Fin Kplus.eventCount,
      (Kplus.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qs
        (Kplus.time j.succ))
    (hfin : ∀ hfinal : Kplus.time (Fin.last Kplus.eventCount) < Kplus.horizon,
      ((Kplus.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl).SpatiallyCanonicalBefore
        ε C1s C2s qs Kplus.horizon) :
    ∀ T : Icc (0 : ℝ) J.horizon, (T : ℝ) < J.horizon →
      ∀ t : Icc (0 : ℝ) (J.restrict T).toHistory.horizon, b ≤ (t : ℝ) →
        ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
          Qall < metricScalarAt
            ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t) x →
          ∃ W : SpatialCanonicalWitness
            ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
            ε (max C1s Cbirth) (max C2s (max Cbirth Cgrad)) x,
            W.capTubeHasNeckChart ε :=
  closed_of_native_slabs_C11RD J Kplus b hqs hQall hzero hBirth hev hfin
    (hshift_of_affine_C11RD countK timeK stageK eventK finalK countJ timeJ stageJ eventJ finalJ
      hKhor hJhor)

end DifferentialGeometry.RicciFlow.LongTime
