import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.AffineJoinNoncollapsePort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedDistanceDataPort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordCanonicalRadiusPort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapseRadius
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

open private overlapCastPoint overlapCastPoint_heq overlap_spatialWitness_transport from DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport
open DifferentialGeometry.RicciFlow.Surgery (metricScalarAt_eq_of_heq)

theorem NativeEstimates.exists_spatialCanonicalWitness_of_strict_birth
    {K : RetainedCoreHistory.{u}}
    {ε C1 C2 C1s C2s qcan qs τmin : ℝ} {Ctime Cgrad : ℝ≥0}
    (hEst : NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad)
    (t : Icc (0 : ℝ) K.horizon) (htop : (t : ℝ) < K.horizon)
    (hbirth : K.time (K.toHistory.activeStage t) < (t : ℝ)) :
    ∀ x : (K.toHistory.stageAt t).Carrier,
      qs < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage t) t) x →
      ∃ W : SpatialCanonicalWitness
        (K.toHistory.stageMetric (K.toHistory.activeStage t) t) ε C1s C2s x,
        W.capTubeHasNeckChart ε := by
  have hdom := K.toHistory.activeStage_mem t
  change ∀ x : (K.stage (K.toHistory.activeStage t)).Carrier, _
  generalize hj : K.toHistory.activeStage t = j at hbirth hdom ⊢
  cases j using Fin.lastCases with
  | last =>
    have hfinal : K.time (Fin.last K.eventCount) < K.horizon := hbirth.trans htop
    intro x hx
    rw [ObservedHistory.stageMetric_last_of_lt (h := hfinal)] at hx ⊢
    exact (hEst.2 hfinal).2.2.2 x t ⟨hbirth, htop⟩ hx
  | cast i =>
    simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc, Set.mem_Ico] at hdom
    intro x hx
    rw [ObservedHistory.stageMetric_castSucc_apply] at hx ⊢
    exact (hEst.1 i).2.2.2 x t ⟨hbirth, hdom.2⟩ hx

theorem exists_spatialCanonicalWitness_on_buffered_same_tail_observation
    {L Kplus J : RetainedCoreHistory.{u}} {a b : ℝ} {offsetK offsetJ : ℕ}
    (AK : AffineEventPrefix L Kplus a offsetK (Fin.last L.eventCount))
    (AJ : AffineEventPrefix L J b offsetJ (Fin.last L.eventCount))
    (hKhor : Kplus.horizon = L.horizon + a)
    (hJhor : J.horizon = L.horizon + b)
    (hKmetric : ∀ s : ℝ,
      HEq (Kplus.toHistory.stageMetric (Fin.last Kplus.eventCount) (s + a))
        (L.toHistory.stageMetric (Fin.last L.eventCount) s))
    (hJmetric : ∀ s : ℝ,
      HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (s + b))
        (L.toHistory.stageMetric (Fin.last L.eventCount) s))
    {ε C1 C2 C1s C2s qcan qs τmin : ℝ} {Ctime Cgrad : ℝ≥0}
    (hEst : NativeEstimates Kplus ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad)
    (T : Icc (0 : ℝ) J.horizon) (hbuffer : (T : ℝ) < J.horizon)
    (t : Icc (0 : ℝ) (J.restrict T).horizon) (hbt : b < (t : ℝ)) :
    let s : Icc (0 : ℝ) L.horizon :=
      ⟨(t : ℝ) - b, sub_nonneg.mpr hbt.le, by
        have htJ : (t : ℝ) ≤ J.horizon := t.property.2.trans T.property.2
        rw [hJhor] at htJ
        linarith⟩
    let tK := AK.shiftTime hKhor s
    Kplus.time (Kplus.toHistory.activeStage tK) < (tK : ℝ) →
    ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
      qs < metricScalarAt
        ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t) x →
      ∃ W : SpatialCanonicalWitness
        ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
        ε C1s C2s x, W.capTubeHasNeckChart ε := by
  dsimp only
  let s : Icc (0 : ℝ) L.horizon :=
    ⟨(t : ℝ) - b, sub_nonneg.mpr hbt.le, by
      have htJ : (t : ℝ) ≤ J.horizon := t.property.2.trans T.property.2
      rw [hJhor] at htJ
      linarith⟩
  let tK := AK.shiftTime hKhor s
  let tJ : Icc (0 : ℝ) J.horizon :=
    ⟨(t : ℝ), t.property.1, t.property.2.trans T.property.2⟩
  have hshiftJ : AJ.shiftTime hJhor s = tJ := by
    apply Subtype.ext
    change (t : ℝ) - b + b = (t : ℝ)
    exact sub_add_cancel _ _
  have htopK : (tK : ℝ) < Kplus.horizon := by
    have htT : (t : ℝ) ≤ (T : ℝ) := t.property.2
    have htJ : (t : ℝ) < J.horizon := htT.trans_lt hbuffer
    rw [hJhor] at htJ
    have h2 : (tK : ℝ) < L.horizon + a := by
      change (t : ℝ) - b + a < L.horizon + a
      linarith
    exact h2.trans_eq hKhor.symm
  have hstageJK : J.toHistory.stageAt tJ = Kplus.toHistory.stageAt tK := by
    have hJ := AJ.stageAt_shift_eq hJhor s
    rw [hshiftJ] at hJ
    exact hJ.trans (AK.stageAt_shift_eq hKhor s).symm
  have hmetricJK :
      HEq (J.toHistory.stageMetric (J.toHistory.activeStage tJ) tJ)
        (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage tK) tK) := by
    have hJ := AJ.sliceMetric_shift_heq hJhor hJmetric s
    rw [hshiftJ] at hJ
    exact hJ.trans (AK.sliceMetric_shift_heq hKhor hKmetric s).symm
  have hstageOJ : (J.restrict T).toHistory.stageAt t = J.toHistory.stageAt tJ :=
    J.toHistory.restrict_stageAt T t
  have hmetricOJ :
      HEq ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
        (J.toHistory.stageMetric (J.toHistory.activeStage tJ) tJ) :=
    J.toHistory.restrict_sliceMetric T t
  intro hbirth x hx
  let xJ := overlapCastPoint hstageOJ x
  let xK := overlapCastPoint hstageJK xJ
  have hxOJ : HEq x xJ := (overlapCastPoint_heq hstageOJ x).symm
  have hxJK : HEq xJ xK := (overlapCastPoint_heq hstageJK xJ).symm
  have hscalarOJ := metricScalarAt_eq_of_heq hstageOJ hmetricOJ hxOJ
  have hscalarJK := metricScalarAt_eq_of_heq hstageJK hmetricJK hxJK
  have hxK : qs < metricScalarAt
      (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage tK) tK) xK := by
    rw [← hscalarJK, ← hscalarOJ]
    exact hx
  obtain ⟨WK, hWK⟩ :=
    hEst.exists_spatialCanonicalWitness_of_strict_birth tK htopK hbirth xK hxK
  obtain ⟨WJ, hWJ, _⟩ := overlap_spatialWitness_transport
    hstageJK.symm hmetricJK.symm hxJK.symm WK hWK
  obtain ⟨WO, hWO, _⟩ := overlap_spatialWitness_transport
    hstageOJ.symm hmetricOJ.symm hxOJ.symm WJ hWJ
  exact ⟨WO, hWO⟩

theorem exists_spatialCanonicalWitness_on_buffered_same_tail_observation_with_birth
    {L Kplus J : RetainedCoreHistory.{u}} {a b : ℝ} {offsetK offsetJ : ℕ}
    (AK : AffineEventPrefix L Kplus a offsetK (Fin.last L.eventCount))
    (AJ : AffineEventPrefix L J b offsetJ (Fin.last L.eventCount))
    (hKhor : Kplus.horizon = L.horizon + a)
    (hJhor : J.horizon = L.horizon + b)
    (hKmetric : ∀ s : ℝ,
      HEq (Kplus.toHistory.stageMetric (Fin.last Kplus.eventCount) (s + a))
        (L.toHistory.stageMetric (Fin.last L.eventCount) s))
    (hJmetric : ∀ s : ℝ,
      HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (s + b))
        (L.toHistory.stageMetric (Fin.last L.eventCount) s))
    {ε C1 C2 C1s C2s qcan qs τmin Cbirth Qbirth : ℝ} {Ctime Cgrad : ℝ≥0}
    (hEst : NativeEstimates Kplus ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad)
    (hqsBirth : qs ≤ Qbirth)
    (hBirth : ∀ tK : Icc (0 : ℝ) Kplus.toHistory.horizon,
      (tK : ℝ) < Kplus.horizon →
      Kplus.time (Kplus.toHistory.activeStage tK) = (tK : ℝ) →
      Kplus.toHistory.activeStage tK ≠ 0 →
      ∀ y : (Kplus.toHistory.stageAt tK).Carrier,
        Qbirth < metricScalarAt
          (Kplus.initialMetric (Kplus.toHistory.activeStage tK)) y →
        ∃ W : SpatialCanonicalWitness
          (Kplus.initialMetric (Kplus.toHistory.activeStage tK))
          ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (T : Icc (0 : ℝ) J.horizon) (hbuffer : (T : ℝ) < J.horizon)
    (t : Icc (0 : ℝ) (J.restrict T).horizon) (hbt : b < (t : ℝ)) :
    ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
      Qbirth < metricScalarAt
        ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t) x →
      ∃ W : SpatialCanonicalWitness
        ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
        ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
        W.capTubeHasNeckChart ε := by
  let s : Icc (0 : ℝ) L.horizon :=
    ⟨(t : ℝ) - b, sub_nonneg.mpr hbt.le, by
      have htJ : (t : ℝ) ≤ J.horizon := t.property.2.trans T.property.2
      rw [hJhor] at htJ
      linarith⟩
  let tK := AK.shiftTime hKhor s
  let tJ : Icc (0 : ℝ) J.horizon :=
    ⟨(t : ℝ), t.property.1, t.property.2.trans T.property.2⟩
  have hshiftJ : AJ.shiftTime hJhor s = tJ := by
    apply Subtype.ext
    change (t : ℝ) - b + b = (t : ℝ)
    exact sub_add_cancel _ _
  have htopK : (tK : ℝ) < Kplus.horizon := by
    have htT : (t : ℝ) ≤ (T : ℝ) := t.property.2
    have htJ : (t : ℝ) < J.horizon := htT.trans_lt hbuffer
    rw [hJhor] at htJ
    have h2 : (tK : ℝ) < L.horizon + a := by
      change (t : ℝ) - b + a < L.horizon + a
      linarith
    exact h2.trans_eq hKhor.symm
  have hstageJK : J.toHistory.stageAt tJ = Kplus.toHistory.stageAt tK := by
    have hJ := AJ.stageAt_shift_eq hJhor s
    rw [hshiftJ] at hJ
    exact hJ.trans (AK.stageAt_shift_eq hKhor s).symm
  have hmetricJK :
      HEq (J.toHistory.stageMetric (J.toHistory.activeStage tJ) tJ)
        (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage tK) tK) := by
    have hJ := AJ.sliceMetric_shift_heq hJhor hJmetric s
    rw [hshiftJ] at hJ
    exact hJ.trans (AK.sliceMetric_shift_heq hKhor hKmetric s).symm
  have hstageOJ : (J.restrict T).toHistory.stageAt t = J.toHistory.stageAt tJ :=
    J.toHistory.restrict_stageAt T t
  have hmetricOJ :
      HEq ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
        (J.toHistory.stageMetric (J.toHistory.activeStage tJ) tJ) :=
    J.toHistory.restrict_sliceMetric T t
  intro x hx
  let xJ := overlapCastPoint hstageOJ x
  let xK := overlapCastPoint hstageJK xJ
  have hxOJ : HEq x xJ := (overlapCastPoint_heq hstageOJ x).symm
  have hxJK : HEq xJ xK := (overlapCastPoint_heq hstageJK xJ).symm
  have hscalarOJ := metricScalarAt_eq_of_heq hstageOJ hmetricOJ hxOJ
  have hscalarJK := metricScalarAt_eq_of_heq hstageJK hmetricJK hxJK
  have hxK : Qbirth < metricScalarAt
      (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage tK) tK) xK := by
    rw [← hscalarJK, ← hscalarOJ]
    exact hx
  have hsource : ∃ WK : SpatialCanonicalWitness
      (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage tK) tK)
      ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) xK,
      WK.capTubeHasNeckChart ε := by
    by_cases hbirth : Kplus.time (Kplus.toHistory.activeStage tK) = (tK : ℝ)
    · have hpositive : 0 < (tK : ℝ) := by
        change 0 < (t : ℝ) - b + a
        have ha := AK.shift_nonneg
        linarith
      have hne : Kplus.toHistory.activeStage tK ≠ 0 := by
        intro hz
        have hb := hbirth
        rw [hz, Kplus.time_zero] at hb
        linarith
      have hmetricBirth :
          Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage tK) tK =
            Kplus.initialMetric (Kplus.toHistory.activeStage tK) := by
        rw [← hbirth]
        exact Kplus.toHistory.stageMetric_initial _
      have hxBirth : Qbirth < metricScalarAt
          (Kplus.initialMetric (Kplus.toHistory.activeStage tK)) xK := by
        rw [← hmetricBirth]
        exact hxK
      obtain ⟨WK, hWK⟩ := hBirth tK htopK hbirth hne xK hxBirth
      rw [hmetricBirth]
      exact ⟨WK.enlargeConstants (le_max_right _ _) (le_max_right _ _),
        hWK.enlarge_constants (le_max_right _ _) (le_max_right _ _)⟩
    · have hstrict : Kplus.time (Kplus.toHistory.activeStage tK) < (tK : ℝ) :=
        lt_of_le_of_ne (Kplus.toHistory.activeStage_time_le tK) hbirth
      obtain ⟨WK, hWK⟩ :=
        hEst.exists_spatialCanonicalWitness_of_strict_birth tK htopK hstrict xK
          (hqsBirth.trans_lt hxK)
      exact ⟨WK.enlargeConstants (le_max_left _ _) (le_max_left _ _),
        hWK.enlarge_constants (le_max_left _ _) (le_max_left _ _)⟩
  obtain ⟨WK, hWK⟩ := hsource
  obtain ⟨WJ, hWJ, _⟩ := overlap_spatialWitness_transport
    hstageJK.symm hmetricJK.symm hxJK.symm WK hWK
  obtain ⟨WO, hWO, _⟩ := overlap_spatialWitness_transport
    hstageOJ.symm hmetricOJ.symm hxOJ.symm WJ hWJ
  exact ⟨WO, hWO⟩

theorem exists_spatialCanonicalWitness_on_buffered_same_tail_observation_with_closed_seam
    {L Kplus J : RetainedCoreHistory.{u}} {a b : ℝ} {offsetK offsetJ : ℕ}
    (AK : AffineEventPrefix L Kplus a offsetK (Fin.last L.eventCount))
    (AJ : AffineEventPrefix L J b offsetJ (Fin.last L.eventCount))
    (hKhor : Kplus.horizon = L.horizon + a)
    (hJhor : J.horizon = L.horizon + b)
    (hKmetric : ∀ s : ℝ,
      HEq (Kplus.toHistory.stageMetric (Fin.last Kplus.eventCount) (s + a))
        (L.toHistory.stageMetric (Fin.last L.eventCount) s))
    (hJmetric : ∀ s : ℝ,
      HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (s + b))
        (L.toHistory.stageMetric (Fin.last L.eventCount) s))
    (PK : OrientedThreeStage.{u}) (gK : PK.Metric)
    (IKplus : InitialIdentification PK gK Kplus.toHistory)
    {ε C1 C2 C1s C2s qcan qs τmin Cbirth Qbirth Qzero Qall : ℝ} {Ctime Cgrad : ℝ≥0}
    (hEst : NativeEstimates Kplus ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad)
    (hqsBirth : qs ≤ Qbirth)
    (hBirth : ∀ tK : Icc (0 : ℝ) Kplus.toHistory.horizon,
      (tK : ℝ) < Kplus.horizon →
      Kplus.time (Kplus.toHistory.activeStage tK) = (tK : ℝ) →
      Kplus.toHistory.activeStage tK ≠ 0 →
      ∀ y : (Kplus.toHistory.stageAt tK).Carrier,
        Qbirth < metricScalarAt
          (Kplus.initialMetric (Kplus.toHistory.activeStage tK)) y →
        ∃ W : SpatialCanonicalWitness
          (Kplus.initialMetric (Kplus.toHistory.activeStage tK))
          ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (hZero : ∀ (V : ObservedHistory.{u}), InitialIdentification PK gK V →
      ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < Qzero)
    (hQall : Qall = max Qbirth Qzero)
    (T : Icc (0 : ℝ) J.horizon) (hbuffer : (T : ℝ) < J.horizon)
    (t : Icc (0 : ℝ) (J.restrict T).horizon) (hbt : b ≤ (t : ℝ)) :
    ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
      Qall < metricScalarAt
        ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t) x →
      ∃ W : SpatialCanonicalWitness
        ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
        ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
        W.capTubeHasNeckChart ε := by
  let s : Icc (0 : ℝ) L.horizon :=
    ⟨(t : ℝ) - b, sub_nonneg.mpr hbt, by
      have htJ : (t : ℝ) ≤ J.horizon := t.property.2.trans T.property.2
      rw [hJhor] at htJ
      linarith⟩
  let tK := AK.shiftTime hKhor s
  let tJ : Icc (0 : ℝ) J.horizon :=
    ⟨(t : ℝ), t.property.1, t.property.2.trans T.property.2⟩
  have hshiftJ : AJ.shiftTime hJhor s = tJ := by
    apply Subtype.ext
    change (t : ℝ) - b + b = (t : ℝ)
    exact sub_add_cancel _ _
  have htopK : (tK : ℝ) < Kplus.horizon := by
    have htT : (t : ℝ) ≤ (T : ℝ) := t.property.2
    have htJ : (t : ℝ) < J.horizon := htT.trans_lt hbuffer
    rw [hJhor] at htJ
    have h2 : (tK : ℝ) < L.horizon + a := by
      change (t : ℝ) - b + a < L.horizon + a
      linarith
    exact h2.trans_eq hKhor.symm
  have hstageJK : J.toHistory.stageAt tJ = Kplus.toHistory.stageAt tK := by
    have hJ := AJ.stageAt_shift_eq hJhor s
    rw [hshiftJ] at hJ
    exact hJ.trans (AK.stageAt_shift_eq hKhor s).symm
  have hmetricJK :
      HEq (J.toHistory.stageMetric (J.toHistory.activeStage tJ) tJ)
        (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage tK) tK) := by
    have hJ := AJ.sliceMetric_shift_heq hJhor hJmetric s
    rw [hshiftJ] at hJ
    exact hJ.trans (AK.sliceMetric_shift_heq hKhor hKmetric s).symm
  have hstageOJ : (J.restrict T).toHistory.stageAt t = J.toHistory.stageAt tJ :=
    J.toHistory.restrict_stageAt T t
  have hmetricOJ :
      HEq ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
        (J.toHistory.stageMetric (J.toHistory.activeStage tJ) tJ) :=
    J.toHistory.restrict_sliceMetric T t
  intro x hx
  let xJ := overlapCastPoint hstageOJ x
  let xK := overlapCastPoint hstageJK xJ
  have hxOJ : HEq x xJ := (overlapCastPoint_heq hstageOJ x).symm
  have hxJK : HEq xJ xK := (overlapCastPoint_heq hstageJK xJ).symm
  have hscalarOJ := metricScalarAt_eq_of_heq hstageOJ hmetricOJ hxOJ
  have hscalarJK := metricScalarAt_eq_of_heq hstageJK hmetricJK hxJK
  have hxK : Qall < metricScalarAt
      (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage tK) tK) xK := by
    rw [← hscalarJK, ← hscalarOJ]
    exact hx
  have hBirthAll : Qbirth ≤ Qall := by
    rw [hQall]
    exact le_max_left _ _
  have hZeroAll : Qzero ≤ Qall := by
    rw [hQall]
    exact le_max_right _ _
  have hsource : ∃ WK : SpatialCanonicalWitness
      (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage tK) tK)
      ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) xK,
      WK.capTubeHasNeckChart ε := by
    by_cases hbirth : Kplus.time (Kplus.toHistory.activeStage tK) = (tK : ℝ)
    · have hmetricBirth :
          Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage tK) tK =
            Kplus.initialMetric (Kplus.toHistory.activeStage tK) := by
        rw [← hbirth]
        exact Kplus.toHistory.stageMetric_initial _
      have hxBirth : Qall < metricScalarAt
          (Kplus.initialMetric (Kplus.toHistory.activeStage tK)) xK := by
        rw [← hmetricBirth]
        exact hxK
      by_cases hz : Kplus.toHistory.activeStage tK = 0
      · have hzeroK : ∀ y : (Kplus.stage (Kplus.toHistory.activeStage tK)).Carrier,
            metricScalarAt (Kplus.initialMetric (Kplus.toHistory.activeStage tK)) y < Qzero := by
          rw [hz]
          exact hZero Kplus.toHistory IKplus
        have hsmall := hzeroK xK
        have hhigh := hZeroAll.trans_lt hxBirth
        exact (not_lt_of_ge hhigh.le hsmall).elim
      · obtain ⟨WK, hWK⟩ := hBirth tK htopK hbirth hz xK (hBirthAll.trans_lt hxBirth)
        rw [hmetricBirth]
        exact ⟨WK.enlargeConstants (le_max_right _ _) (le_max_right _ _),
          hWK.enlarge_constants (le_max_right _ _) (le_max_right _ _)⟩
    · have hstrict : Kplus.time (Kplus.toHistory.activeStage tK) < (tK : ℝ) :=
        lt_of_le_of_ne (Kplus.toHistory.activeStage_time_le tK) hbirth
      obtain ⟨WK, hWK⟩ :=
        hEst.exists_spatialCanonicalWitness_of_strict_birth tK htopK hstrict xK
          (hqsBirth.trans_lt (hBirthAll.trans_lt hxK))
      exact ⟨WK.enlargeConstants (le_max_left _ _) (le_max_left _ _),
        hWK.enlarge_constants (le_max_left _ _) (le_max_left _ _)⟩
  obtain ⟨WK, hWK⟩ := hsource
  obtain ⟨WJ, hWJ, _⟩ := overlap_spatialWitness_transport
    hstageJK.symm hmetricJK.symm hxJK.symm WK hWK
  obtain ⟨WO, hWO, _⟩ := overlap_spatialWitness_transport
    hstageOJ.symm hmetricOJ.symm hxOJ.symm WJ hWJ
  exact ⟨WO, hWO⟩

end DifferentialGeometry.RicciFlow.Surgery
