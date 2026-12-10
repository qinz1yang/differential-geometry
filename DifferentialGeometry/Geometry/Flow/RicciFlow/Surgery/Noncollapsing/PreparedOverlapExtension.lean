module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.AffineHistoryParabolicBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedObservationData
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.GeometricObservationFineQualityPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordAccuracy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Metric.PullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionCompatibleFlows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ReducedAction
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Topology.LocallyConstant.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Metric.Noncollapsing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBackwardStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryHorizonExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryExtendAt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniformObservationEstimates
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport

public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

open DifferentialGeometry.RicciFlow.Surgery (overlapCastPoint overlapCastPoint_heq overlap_spatialWitness_transport)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (metricScalarAt_eq_of_heq)

theorem NativeEstimates.exists_spatialCanonicalWitness_of_strict_birth
    {K : RetainedCoreHistory.{u}}
    {ε C1 C2 C1s C2s qcan qs τmin : ℝ} {Ctime Cgrad : ℝ≥0}
    (hEst : NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad)
    (t : Icc (0 : ℝ) K.horizon) (htop : (t : ℝ) < K.horizon)
    (hbirth : K.time (K.toHistory.activeStage t) < (t : ℝ)) :
    ∀ x : (K.toHistory.stageAt t).Carrier,
      qs < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage t) t) x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
        (K.toHistory.stageMetric (K.toHistory.activeStage t) t) ε C1s C2s x,
        W.capTubeHasNeckChart ε := by
  have hdom := K.toHistory.activeStage_mem t
  change ∀ x : (K.stage (K.toHistory.activeStage t)).Carrier, _
  generalize hj : K.toHistory.activeStage t = j at hbirth hdom ⊢
  cases j using Fin.lastCases with
  | last =>
    have hfinal : K.time (Fin.last K.eventCount) < K.horizon := hbirth.trans htop
    intro x hx
    rw [EventData.ObservedHistory.stageMetric_last_of_lt (h := hfinal)] at hx ⊢
    exact (hEst.2 hfinal).2.2.2 x t ⟨hbirth, htop⟩ hx
  | cast i =>
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc, Set.mem_Ico] at hdom
    intro x hx
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply] at hx ⊢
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
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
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
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          (Kplus.initialMetric (Kplus.toHistory.activeStage tK))
          ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (T : Icc (0 : ℝ) J.horizon) (hbuffer : (T : ℝ) < J.horizon)
    (t : Icc (0 : ℝ) (J.restrict T).horizon) (hbt : b < (t : ℝ)) :
    ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
      Qbirth < metricScalarAt
        ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t) x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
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
  have hsource : ∃ WK : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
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
    (PK : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (gK : PK.Metric)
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
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          (Kplus.initialMetric (Kplus.toHistory.activeStage tK))
          ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (hZero : ∀ (V : EventData.ObservedHistory.{u}), InitialIdentification PK gK V →
      ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < Qzero)
    (hQall : Qall = max Qbirth Qzero)
    (T : Icc (0 : ℝ) J.horizon) (hbuffer : (T : ℝ) < J.horizon)
    (t : Icc (0 : ℝ) (J.restrict T).horizon) (hbt : b ≤ (t : ℝ)) :
    ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
      Qall < metricScalarAt
        ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t) x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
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
  have hsource : ∃ WK : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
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

section PreparedObservationEstimatesMerge

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem exists_prepared_extension_with_old_and_tail_nativeEstimates :
    ∃ εbar : ℝ, 0 < εbar ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ εbar →
    ∃ (C1 C2 C1s C2s Cs τmin : ℝ) (Ctime Cgrad : ℝ≥0),
      1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 1 ≤ Cs ∧ 0 < τmin ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ (p₀ : CutoffParameters) (δb ρb κOld qOld qsOld : ℝ),
      0 < δb ∧ 0 < ρb ∧ 0 < κOld ∧ 0 < qOld ∧
      qOld ≤ qsOld ∧ qsOld ≤ Cs * qOld ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
    ∀ (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
      (p : CutoffParameters)
      (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
      H.horizon < B → H.IsCanonicalCutoffRecordFamily p₀ δb ρb old →
      HistoryEventControl H →
    ∀ R : ℝ, 0 < R →
    ∃ κTail qTail qsTail ρ : ℝ,
      0 < κTail ∧ 0 < qTail ∧ qTail ≤ qsTail ∧ qsTail ≤ Cs * qTail ∧
      0 < ρ ∧ ρ ≤ R ∧ qsTail ≤ (ρ ^ 2)⁻¹ ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (K : RetainedCoreHistory.{u})
      (_IK : InitialIdentification (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount)) K.toHistory)
      (pB pF : CutoffParameters) (δbound ρbound : ℝ)
      (native : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pF)
      (J : RetainedCoreHistory.{u}) (IJ : InitialIdentification P g J.toHistory)
      (A : AffineEventPrefix K J (H.time (Fin.last H.eventCount)) H.eventCount
        (Fin.last K.eventCount))
      (I : RawInitialPrefix H J) (q : CutoffParameters)
      (records : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q),
      K.horizon = B - H.time (Fin.last H.eventCount) ∧
      J.horizon = B ∧ IH.IsPrefixOf IJ ∧
      HistoryEventControl K ∧ HistoryEventControl J ∧
      K.IsCanonicalCutoffRecordFamily pB δbound ρbound native ∧
      J.IsCanonicalCutoffRecordFamily p₀ δb ρb records ∧
      K.NoncollapsedBefore κTail ε K.horizon ∧ J.NoncollapsedBefore κOld ε J.horizon ∧
      NativeEstimates J ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
      NativeEstimates K ε C1 C2 C1s C2s qTail qsTail τmin Ctime Cgrad ∧
      pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
      (∀ i : Fin K.eventCount,
        pF.delta (K.time i.succ) ≤ δcut ∧
        pF.neckRadius (K.time i.succ) ≤ min ρ ρcut) ∧
      (∀ t : ℝ, HEq
        (J.toHistory.stageMetric (Fin.last J.eventCount)
          (t + H.time (Fin.last H.eventCount)))
        (K.toHistory.stageMetric (Fin.last K.eventCount) t)) ∧
      (∀ i : Fin H.eventCount,
        HEq (records (i.castLE I.count_le)).nominalRadius (old i).nominalRadius ∧
        HEq (records (i.castLE I.count_le)).delta (old i).delta ∧
        HEq (records (i.castLE I.count_le)).order (old i).order ∧
        HEq (records (i.castLE I.count_le)).neck (old i).neck ∧
        HEq (records (i.castLE I.count_le)).static (old i).static) ∧
      ∀ i : Fin K.eventCount,
        HEq (records (A.eventIndex i)).nominalRadius (native i).nominalRadius ∧
        HEq (records (A.eventIndex i)).delta (native i).delta ∧
        HEq (records (A.eventIndex i)).order (native i).order ∧
        HEq (records (A.eventIndex i)).neck (native i).neck := by
  obtain ⟨εbar, hεbar, analytic⟩ := exists_uniform_observation_estimates.{u}
  refine ⟨εbar, hεbar, ?_⟩
  intro ε hε hε11 hεbar'
  obtain ⟨C1, C2, C1s, C2s, Cs, τmin, Ctime, Cgrad,
    hC1, hC2, hC1s, hC2s, hCs, hτmin, analytic⟩ := analytic ε hε hε11 hεbar'
  refine ⟨C1, C2, C1s, C2s, Cs, τmin, Ctime, Cgrad,
    hC1, hC2, hC1s, hC2s, hCs, hτmin, ?_⟩
  intro P g B hB
  obtain ⟨εLocal, κLocal, hεLocal, _, hκLocal, prepare⟩ :=
    exists_prepared_geometric_observation_extension_before_quality P g B hB
  obtain ⟨κOld, hκOld, enlargeOld⟩ :=
    History.exists_noncollapsedBefore_radius_enlargement hκLocal hεLocal hε
  obtain ⟨qOld, qsOld, δOld, ρOld, εOld, DOld, mOld,
    hqOld, hqsOld, hqsOldC, hδOld, hρOld, hεOld, hDOld, oldAnalytic⟩ :=
    analytic P g B κOld hB hκOld
  obtain ⟨p₀, δb, ρb, hδb, hδbOld, hρb, hρbOld,
    haccOld, hDOldClass, hmOldClass, hcap, hrecOld, extend⟩ :=
    prepare δOld ρOld εOld DOld mOld hδOld hρOld hεOld hDOld
  refine ⟨p₀, δb, ρb, κOld, qOld, qsOld, hδb, hρb, hκOld,
    hqOld, hqsOld, hqsOldC, hcap, ?_⟩
  intro H IH p old hHB hold hcontrol R hR
  obtain ⟨εK, κK, κJ, hεK, _, hκK, _, make⟩ := extend H IH p old hHB hold hcontrol
  obtain ⟨κTail, hκTail, enlargeTail⟩ :=
    History.exists_noncollapsedBefore_radius_enlargement hκK hεK hε
  have hBtail : 0 < B - H.time (Fin.last H.eventCount) :=
    sub_pos.mpr (H.time_le_horizon.trans_lt hHB)
  obtain ⟨qTail, qsTail, δTail, ρTail, εTail, DTail, mTail,
    hqTail, hqsTail, hqsTailC, hδTail, hρTail, hεTail, hDTail, tailAnalytic⟩ :=
    analytic (H.stage (Fin.last H.eventCount)) (H.initialMetric (Fin.last H.eventCount))
      (B - H.time (Fin.last H.eventCount)) κTail hBtail hκTail
  obtain ⟨ρ, hρ, hρR, hqsρ⟩ := DifferentialGeometry.Analysis.Calculus.exists_pos_le_and_le_inv_sq hR (hqTail.trans_le hqsTail)
  refine ⟨κTail, qTail, qsTail, ρ, hκTail, hqTail, hqsTail, hqsTailC,
    hρ, hρR, hqsρ, ?_⟩
  intro δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  obtain ⟨K, IK, pB, pF, δbound, ρbound, v, native,
    hKB, _, hcontrolK, hncK, hfixedF, hrcF, hacc, hrad, hord,
    hδbound, hδ, hρbound, hρboundLe, hrecF, hv, hfamily, hdebit,
    hwin, hrecK, hD, hm, haccPrefix, join⟩ :=
    make (min δTail δcut) (min ρTail (min ρ ρcut))
      (min εTail εcut) (max DTail Dcut) (max mTail mcut)
      (lt_min hδTail hδcut) (lt_min hρTail (lt_min hρ hρcut))
      (lt_min hεTail hεcut) (lt_max_of_lt_right hDcut)
  have hncTail := enlargeTail K K.horizon hncK
  have htailEst := tailAnalytic pB δbound ρbound
    (hfamily.2.2.2.1.symm.le.trans (hacc.trans (min_le_left _ _)))
    ((le_max_left _ _).trans (hrad.trans hfamily.2.1.le))
    ((le_max_left _ _).trans (hord.trans hfamily.2.2.1.le))
    (hδ.trans (min_le_left _ _)) (hρboundLe.trans (min_le_left _ _)) hrecF
    K IK pF native hKB.le hfamily hncTail
  let c := H.time (Fin.last H.eventCount)
  let pC := pF.withModelWindow p.modelRadius p.modelOrder p.modelAccuracy
    p.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccPrefix)
  let q := p.spliceAfter (translateCutoffParameters pC c) H.horizon
  obtain ⟨J, A, I, hn, records, hp, IJ, hIJ, hJB, hcontrolJ, hncJ,
    hclassJ, hncSame, hstaticJ, hmetric, hpast, hwinJ, hOld, hTail⟩ := join
  have hncOld : J.NoncollapsedBefore κOld ε J.horizon := by
    rw [hJB]
    exact enlargeOld J B hncSame
  have holdEst := oldAnalytic p₀ δb ρb haccOld hDOldClass hmOldClass
    hδbOld hρbOld hrecOld J IJ q records hJB.le hclassJ hncOld
  refine ⟨K, IK, pB, pF, δbound, ρbound, native, J, IJ, A, I, q, records,
    hKB, hJB, hIJ, hcontrolK, hcontrolJ, hfamily, hclassJ, hncTail, hncOld,
    holdEst, htailEst, hacc.trans (min_le_right _ _),
    (le_max_right _ _).trans hrad, (le_max_right _ _).trans hord,
    ?_, hmetric, hOld, ?_⟩
  · intro i
    exact ⟨(hfamily.2.2.2.2.2.2.1 i).trans (hδ.trans (min_le_right _ _)),
      (hfamily.2.2.2.2.2.2.2 i).trans (hρboundLe.trans (min_le_right _ _))⟩
  · intro i
    exact ⟨(hTail i).1, (hTail i).2.1, (hTail i).2.2.1, (hTail i).2.2.2.1⟩

theorem exists_prepared_extension_with_reserved_later_class :
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter εbar : ℝ), 4 ≤ recenter ∧ 0 < εbar ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ εbar →
    ∃ (C1 C2 C1s C2s Cs τmin : ℝ) (Ctime Cgrad : ℝ≥0),
      1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 1 ≤ Cs ∧ 0 < τmin ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ (p₀ : CutoffParameters) (δb ρb κOld qOld qsOld : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ 0 < ρb ∧ 0 < κOld ∧ 0 < qOld ∧ qOld ≤ qsOld ∧ qsOld ≤ Cs * qOld ∧
    ∀ (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
      (p : CutoffParameters)
      (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
      H.horizon < B → H.IsCanonicalCutoffRecordFamily p₀ δb ρb old →
      HistoryEventControl H →
    ∀ Bfuture R : ℝ, B < Bfuture → 0 < R →
    ∃ (pNew : CutoffParameters) (δNew ρNew κNew qNew qsNew ρ εClass κClass : ℝ),
      pNew.fixed = fixed ∧ pNew.recenterConstant = recenter ∧
      0 < δNew ∧ 0 < ρNew ∧ 0 < κNew ∧ 0 < qNew ∧
      qNew ≤ qsNew ∧ qsNew ≤ Cs * qNew ∧
      0 < ρ ∧ ρ ≤ R ∧ qsNew ≤ (ρ ^ 2)⁻¹ ∧
      0 < εClass ∧ εClass < 1 / 11 ∧ 0 < κClass ∧
      PreparedGeometricObservationExtension
        (H.stage (Fin.last H.eventCount)) (H.initialMetric (Fin.last H.eventCount))
        (Bfuture - H.time (Fin.last H.eventCount)) εClass κClass pNew δNew ρNew ∧
      (∀ (L : RetainedCoreHistory.{u})
        (_IL : InitialIdentification (H.stage (Fin.last H.eventCount))
          (H.initialMetric (Fin.last H.eventCount)) L.toHistory)
        (pL : CutoffParameters)
        (records : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
        L.horizon ≤ Bfuture - H.time (Fin.last H.eventCount) →
        L.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
        L.NoncollapsedBefore κNew ε L.horizon) ∧
      (∀ (L : RetainedCoreHistory.{u})
        (_IL : InitialIdentification (H.stage (Fin.last H.eventCount))
          (H.initialMetric (Fin.last H.eventCount)) L.toHistory)
        (pL : CutoffParameters)
        (records : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
        L.horizon ≤ Bfuture - H.time (Fin.last H.eventCount) →
        L.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
        NativeEstimates L ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad) ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (L : RetainedCoreHistory.{u})
      (_IL : InitialIdentification (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount)) L.toHistory)
      (pF pReserve : CutoffParameters)
      (native : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pF)
      (reserved : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pReserve)
      (J : RetainedCoreHistory.{u}) (IJ : InitialIdentification P g J.toHistory)
      (A : AffineEventPrefix L J (H.time (Fin.last H.eventCount)) H.eventCount
        (Fin.last L.eventCount))
      (I : RawInitialPrefix H J) (q : CutoffParameters)
      (records : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q),
      L.horizon = B - H.time (Fin.last H.eventCount) ∧ J.horizon = B ∧ IH.IsPrefixOf IJ ∧
      HistoryEventControl L ∧ HistoryEventControl J ∧
      L.IsCanonicalCutoffRecordFamily pNew δNew ρNew reserved ∧
      J.IsCanonicalCutoffRecordFamily p₀ δb ρb records ∧
      L.NoncollapsedBefore κNew ε L.horizon ∧ J.NoncollapsedBefore κOld ε J.horizon ∧
      NativeEstimates J ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
      NativeEstimates L ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
      pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
      (∀ i : Fin L.eventCount,
        pF.delta (L.time i.succ) ≤ δcut ∧
        pF.neckRadius (L.time i.succ) ≤ min ρ ρcut) ∧
      (∀ t : ℝ, HEq
        (J.toHistory.stageMetric (Fin.last J.eventCount)
          (t + H.time (Fin.last H.eventCount)))
        (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
      (∀ i : Fin H.eventCount,
        HEq (records (i.castLE I.count_le)).nominalRadius (old i).nominalRadius ∧
        HEq (records (i.castLE I.count_le)).delta (old i).delta ∧
        HEq (records (i.castLE I.count_le)).order (old i).order ∧
        HEq (records (i.castLE I.count_le)).neck (old i).neck ∧
        HEq (records (i.castLE I.count_le)).static (old i).static) ∧
      (∀ i : Fin L.eventCount,
        HEq (records (A.eventIndex i)).nominalRadius (native i).nominalRadius ∧
        HEq (records (A.eventIndex i)).delta (native i).delta ∧
        HEq (records (A.eventIndex i)).order (native i).order ∧
        HEq (records (A.eventIndex i)).neck (native i).neck) ∧
      ∃ (hwinNew : ∀ i b, ((native i).static b).hasLinkedCanonicalWindow)
        (_hrecKNew : RecordHypFar (5 / 4) L native)
        (hDNew : pNew.modelRadius ≤ pF.modelRadius)
        (hmNew : pNew.modelOrder ≤ pF.modelOrder)
        (haccNew : pF.modelAccuracy ≤ pNew.modelAccuracy),
        pReserve = pF.withModelWindow pNew.modelRadius pNew.modelOrder pNew.modelAccuracy
          pNew.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccNew) ∧
        ∀ i : Fin L.eventCount, HEq (reserved i)
          ((native i).restrictModelWindow (fun b => (hwinNew i b).hasCanonicalWindow)
              pNew.modelRadius_pos
            hDNew hmNew haccNew) := by
  obtain ⟨fixed, recenter, hrecenter, prepareClass⟩ :=
    exists_common_prepared_geometric_observation_extension_before_quality.{u}
  obtain ⟨εbar, hεbar, analytic⟩ := exists_uniform_observation_estimates.{u}
  refine ⟨fixed, recenter, εbar, hrecenter, hεbar, ?_⟩
  intro ε hε hε11 hεbar'
  obtain ⟨C1, C2, C1s, C2s, Cs, τmin, Ctime, Cgrad,
    hC1, hC2, hC1s, hC2s, hCs, hτmin, analytic⟩ := analytic ε hε hε11 hεbar'
  refine ⟨C1, C2, C1s, C2s, Cs, τmin, Ctime, Cgrad,
    hC1, hC2, hC1s, hC2s, hCs, hτmin, ?_⟩
  intro P g B hB
  obtain ⟨εLocal, κLocal, hεLocal, _, hκLocal, prepareOld⟩ := prepareClass P g B hB
  obtain ⟨κOld, hκOld, enlargeOld⟩ :=
    History.exists_noncollapsedBefore_radius_enlargement hκLocal hεLocal hε
  obtain ⟨qOld, qsOld, δOld, ρOld, εOld, DOld, mOld,
    hqOld, hqsOld, hqsOldC, hδOld, hρOld, hεOld, hDOld, oldAnalytic⟩ :=
    analytic P g B κOld hB hκOld
  obtain ⟨p₀, δb, ρb, hfixedOld, hrcOld, hδb, hδbOld, hρb, hρbOld,
    haccOld, hDOldClass, hmOldClass, hcapOld, hrecOld, hncOldClass, extend⟩ :=
    prepareOld δOld ρOld εOld DOld mOld hδOld hρOld hεOld hDOld
  refine ⟨p₀, δb, ρb, κOld, qOld, qsOld, hfixedOld, hrcOld,
    hδb, hρb, hκOld, hqOld, hqsOld, hqsOldC, ?_⟩
  intro H IH p old hHB hold hcontrol Bfuture R hBfuture hR
  have hFuture : 0 < Bfuture - H.time (Fin.last H.eventCount) :=
    sub_pos.mpr (H.time_le_horizon.trans_lt (hHB.trans hBfuture))
  obtain ⟨εNewLocal, κNewLocal, hεNewLocal, hεNewLocal11, hκNewLocal, prepareNew⟩ :=
    prepareClass (H.stage (Fin.last H.eventCount)) (H.initialMetric (Fin.last H.eventCount))
      (Bfuture - H.time (Fin.last H.eventCount)) hFuture
  obtain ⟨κNew, hκNew, enlargeNew⟩ :=
    History.exists_noncollapsedBefore_radius_enlargement hκNewLocal hεNewLocal hε
  obtain ⟨qNew, qsNew, δAnalNew, ρAnalNew, εAnalNew, DAnalNew, mAnalNew,
    hqNew, hqsNew, hqsNewC, hδAnalNew, hρAnalNew, hεAnalNew, hDAnalNew, newAnalytic⟩ :=
    analytic (H.stage (Fin.last H.eventCount)) (H.initialMetric (Fin.last H.eventCount))
      (Bfuture - H.time (Fin.last H.eventCount)) κNew hFuture hκNew
  obtain ⟨pNew, δNew, ρNew, hfixedNew, hrcNew, hδNew, hδNewAnal, hρNew, hρNewAnal,
    haccNewAnal, hDNewAnal, hmNewAnal, hcapNew, hrecNew, hncNewClass, extendNew⟩ :=
    prepareNew δAnalNew ρAnalNew εAnalNew DAnalNew mAnalNew
      hδAnalNew hρAnalNew hεAnalNew hDAnalNew
  have newNoncollapse : ∀ (L : RetainedCoreHistory.{u})
      (IL : InitialIdentification (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount)) L.toHistory)
      (pL : CutoffParameters)
      (records : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
      L.horizon ≤ Bfuture - H.time (Fin.last H.eventCount) →
      L.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
      L.NoncollapsedBefore κNew ε L.horizon := by
    intro L IL pL records hLB hclass
    exact enlargeNew L L.horizon (hncNewClass L IL pL records hLB hclass)
  have newEstimates : ∀ (L : RetainedCoreHistory.{u})
      (IL : InitialIdentification (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount)) L.toHistory)
      (pL : CutoffParameters)
      (records : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
      L.horizon ≤ Bfuture - H.time (Fin.last H.eventCount) →
      L.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
      NativeEstimates L ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad := by
    intro L IL pL records hLB hclass
    exact newAnalytic pNew δNew ρNew haccNewAnal hDNewAnal hmNewAnal
      hδNewAnal hρNewAnal hrecNew L IL pL records hLB hclass
      (newNoncollapse L IL pL records hLB hclass)
  obtain ⟨ρ, hρ, hρR, hqsρ⟩ := DifferentialGeometry.Analysis.Calculus.exists_pos_le_and_le_inv_sq hR (hqNew.trans_le hqsNew)
  refine ⟨pNew, δNew, ρNew, κNew, qNew, qsNew, ρ, εNewLocal, κNewLocal,
    hfixedNew, hrcNew, hδNew, hρNew, hκNew, hqNew, hqsNew, hqsNewC, hρ, hρR, hqsρ,
    hεNewLocal, hεNewLocal11, hκNewLocal, extendNew, newNoncollapse, newEstimates, ?_⟩
  intro δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  obtain ⟨εK, κK, κJ, _, _, _, _, make⟩ := extend H IH p old hHB hold hcontrol
  obtain ⟨L, IL, pB, pF, δbound, ρbound, v, native,
    hLB, _, hcontrolL, hncL, hfixedF, hrcF, hacc, hrad, hord,
    hδbound, hδ, hρbound, hρboundLe, hrecF, hv, hfamily, hdebit,
    hwin, hrecK, hD, hm, haccPrefix, join⟩ :=
    make (min δNew δcut) (min ρNew (min ρ ρcut))
      (min pNew.modelAccuracy εcut) (max pNew.modelRadius Dcut) (max pNew.modelOrder mcut)
      (lt_min hδNew hδcut) (lt_min hρNew (lt_min hρ hρcut))
      (lt_min pNew.modelAccuracy_pos hεcut) (lt_max_of_lt_right hDcut)
  have hDNew : pNew.modelRadius ≤ pF.modelRadius := (le_max_left _ _).trans hrad
  have hmNew : pNew.modelOrder ≤ pF.modelOrder := (le_max_left _ _).trans hord
  have haccNew : pF.modelAccuracy ≤ pNew.modelAccuracy := hacc.trans (min_le_left _ _)
  let pReserve := pF.withModelWindow pNew.modelRadius pNew.modelOrder pNew.modelAccuracy
    pNew.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccNew)
  let reserved := fun i : Fin L.eventCount => (native i).restrictModelWindow
    (fun b => (hwin i b).hasCanonicalWindow) pNew.modelRadius_pos hDNew hmNew haccNew
  have hclassNew : L.IsCanonicalCutoffRecordFamily pNew δNew ρNew reserved := by
    refine ⟨hfixedF.trans (hold.1.trans (hfixedOld.trans hfixedNew.symm)),
      rfl, rfl, rfl,
      hrcF.trans (hold.2.2.2.2.1.trans (hrcOld.trans hrcNew.symm)), ?_, ?_, ?_⟩
    · intro i b
      exact (native i).hasCanonicalWindow_restrictModelWindow
          (fun b => (hwin i b).hasCanonicalWindow)
        pNew.modelRadius_pos hDNew hmNew haccNew hcapNew b
    · intro i
      exact (hfamily.2.2.2.2.2.2.1 i).trans (hδ.trans (min_le_left _ _))
    · intro i
      exact (hfamily.2.2.2.2.2.2.2 i).trans (hρboundLe.trans (min_le_left _ _))
  have hLFuture : L.horizon ≤ Bfuture - H.time (Fin.last H.eventCount) :=
    hLB.trans_le (sub_le_sub_right hBfuture.le _)
  have hncNew := newNoncollapse L IL pReserve reserved hLFuture hclassNew
  have hnewEst := newEstimates L IL pReserve reserved hLFuture hclassNew
  let c := H.time (Fin.last H.eventCount)
  let pC := pF.withModelWindow p.modelRadius p.modelOrder p.modelAccuracy
    p.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccPrefix)
  let q := p.spliceAfter (translateCutoffParameters pC c) H.horizon
  obtain ⟨J, A, I, hn, records, hp, IJ, hIJ, hJB, hcontrolJ, hncJ,
    hclassJ, hncSame, hstaticJ, hmetric, hpast, hwinJ, hOld, hTail⟩ := join
  have hncOld : J.NoncollapsedBefore κOld ε J.horizon := by
    rw [hJB]
    exact enlargeOld J B hncSame
  have holdEst := oldAnalytic p₀ δb ρb haccOld hDOldClass hmOldClass
    hδbOld hρbOld hrecOld J IJ q records hJB.le hclassJ hncOld
  refine ⟨L, IL, pF, pReserve, native, reserved, J, IJ, A, I, q, records,
    hLB, hJB, hIJ, hcontrolL, hcontrolJ, hclassNew, hclassJ, hncNew, hncOld,
    holdEst, hnewEst, hacc.trans (min_le_right _ _),
    (le_max_right _ _).trans hrad, (le_max_right _ _).trans hord,
    ?_, hmetric, hOld, ?_, ?_⟩
  · intro i
    exact ⟨(hfamily.2.2.2.2.2.2.1 i).trans (hδ.trans (min_le_right _ _)),
      (hfamily.2.2.2.2.2.2.2 i).trans (hρboundLe.trans (min_le_right _ _))⟩
  · intro i
    exact ⟨(hTail i).1, (hTail i).2.1, (hTail i).2.2.1, (hTail i).2.2.2.1⟩
  · exact ⟨hwin, hrecK, hDNew, hmNew, haccNew, rfl, fun _ => HEq.rfl⟩

end DifferentialGeometry.RicciFlow.Surgery

end

end PreparedObservationEstimatesMerge
