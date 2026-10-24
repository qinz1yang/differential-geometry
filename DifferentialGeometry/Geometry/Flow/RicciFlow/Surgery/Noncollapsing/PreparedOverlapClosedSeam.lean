import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedOverlapClosedBirth
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Noncollapsing.PreparedNativeCertificateDataPort
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.AffineHistoryParabolicBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedDistanceDataPort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedNativeCertificateDataPort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedObservationData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedOverlapExtension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabEndpoints
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffParameterGluing
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordModelRestriction.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.History
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryExtension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LinkedCanonicalWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCap
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerBookkeeping
import DifferentialGeometry.Geometry.Neck.CapProfile

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery

open private exists_prepared_two_overlap_extension_with_closed_birth_with_native_certificate_with_reserve_quality from
  DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedOverlapClosedBirth
universe u

private theorem exists_prepared_two_overlap_extension_with_closed_seam_with_native_certificate_with_reserve_quality
    (Dstar εReserve : ℝ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve)
    (certificate : RetainedCoreHistory.{u} → Prop)
    (fixed : StaticCapScaffold) (recenter : ℝ)
    (prepareClass : PreparedClassProviderWithNative certificate fixed recenter)
    (ε C1 C2 C1s C2s Cs τmin Cbirth : ℝ) (Ctime Cgrad : ℝ≥0) (hε : 0 < ε)
    (hstr : 1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 0 < τmin ∧ ε ≤ εStrong.{u})
    (analytic :
      ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ ε K.horizon →
        NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
    (pH : CutoffParameters)
    (recordsH : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH)
    (hfixedH : pH.fixed = fixed) (hrcH : pH.recenterConstant = recenter)
    (hcapH : StandardCap.transitionEnd < pH.modelRadius + 1)
    (hcontrolH : HistoryEventControl H)
    (hwinH : ∀ i b, ((recordsH i).static b).hasCanonicalWindow)
    (κH : ℝ) (hκH : 0 < κH) (hncH : H.NoncollapsedBefore κH ε H.horizon)
    (PK : OrientedThreeStage.{u}) (gK : PK.Metric)
    (K : RetainedCoreHistory.{u}) (IK : InitialIdentification PK gK K.toHistory)
    (pOld : CutoffParameters) (δOld ρOld B εOld κClass κOld qOld qsOld QbirthOld QzeroOld QallOld : ℝ)
    (hQbirthOld : max 1 (max qOld qsOld) ≤ QbirthOld)
    (pK : CutoffParameters)
    (recordsK : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pK)
    (hclassK : K.IsCanonicalCutoffRecordFamily pOld δOld ρOld recordsK)
    (hfixedOld : pOld.fixed = fixed) (hrcOld : pOld.recenterConstant = recenter)
    (hcontrolK : HistoryEventControl K)
    (oldExtension : PreparedGeometricObservationExtensionWithNative certificate PK gK B εOld κClass pOld δOld ρOld)
    (oldControl : ∀ (V : RetainedCoreHistory.{u})
      (_IV : InitialIdentification PK gK V.toHistory) (pV : CutoffParameters)
      (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
      V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily pOld δOld ρOld records →
      V.NoncollapsedBefore κOld ε V.horizon ∧
      NativeEstimates V ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
      ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
        (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
        V.toHistory.activeStage t ≠ 0 →
        ∀ y : (V.toHistory.stageAt t).Carrier,
          QbirthOld < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
          ∃ W : SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
            ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (hZeroOld : ∀ (V : ObservedHistory.{u}), InitialIdentification PK gK V →
      ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < QzeroOld)
    (hQallOld : QallOld = max QbirthOld QzeroOld)
    (c : ℝ) (offset : ℕ)
    (Aold : AffineEventPrefix K H c offset (Fin.last K.eventCount))
    (hHhor : H.horizon = K.horizon + c) (hKB : K.horizon < B)
    (Bfuture R : ℝ) (hBfuture : B < Bfuture) (hR : 0 < R) :
    ∃ (pNew : CutoffParameters)
      (δNew ρNew εNew κNewClass κNew qNew qsNew QzeroNew QbirthNew QallNew r κJ : ℝ),
      Dstar ≤ pNew.modelRadius ∧ pNew.modelAccuracy ≤ εReserve ∧
      2 ≤ pNew.modelOrder ∧ 32 * QallNew * ρNew ^ 2 ≤ 1 ∧
      (∃ C1h C2h qh : ℝ, 1 ≤ C1h ∧ 1 ≤ C2h ∧ C1h ≤ strongC1.{u} ε C1 ∧
        C2h ≤ strongC2.{u} ε C2 Cgrad ∧ qsNew ≤ qh ∧
        ∀ (V : RetainedCoreHistory.{u})
          (_IV : InitialIdentification (K.stage (Fin.last K.eventCount))
            (K.initialMetric (Fin.last K.eventCount)) V.toHistory)
          (pV : CutoffParameters)
          (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
          V.horizon ≤ Bfuture - K.time (Fin.last K.eventCount) →
          V.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
          RecordHypFar (5 / 4) V records →
          V.EventSlabsStronglyCanonicalFull ε ε C1h C2h qh (Fin.last V.eventCount) ∧
          ∀ hfinal : V.time (Fin.last V.eventCount) < V.horizon,
            V.StronglyCanonicalBeforeFull (Fin.last V.eventCount)
              ((V.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl) ε ε C1h C2h qh
              V.horizon) ∧
      pNew.fixed = fixed ∧ pNew.recenterConstant = recenter ∧
      0 < δNew ∧ 0 < ρNew ∧ 0 < εNew ∧ εNew < 1 / 11 ∧
      0 < κNewClass ∧ 0 < κNew ∧ 0 < qNew ∧ qNew ≤ qsNew ∧ qsNew ≤ Cs * qNew ∧
      0 < QzeroNew ∧ max 1 (max qNew qsNew) ≤ QbirthNew ∧
      QallNew = max QbirthNew QzeroNew ∧ 0 < QallNew ∧
      0 < r ∧ r ≤ R ∧ QallNew ≤ (r ^ 2)⁻¹ ∧ 0 < κJ ∧
      StandardCap.transitionEnd < pNew.modelRadius + 1 ∧
      pNew.recenterConstant * δNew ≤ 1 / 2 ∧
      (∀ (V : ObservedHistory.{u}),
        InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V →
        ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < QzeroNew) ∧
      PreparedGeometricObservationExtensionWithNative certificate
        (K.stage (Fin.last K.eventCount)) (K.initialMetric (Fin.last K.eventCount))
        (Bfuture - K.time (Fin.last K.eventCount)) εNew κNewClass pNew δNew ρNew ∧
      (∀ (V : RetainedCoreHistory.{u})
        (_IV : InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V.toHistory)
        (pV : CutoffParameters)
        (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
        V.horizon ≤ Bfuture - K.time (Fin.last K.eventCount) →
        V.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
        V.NoncollapsedBefore κNew ε V.horizon ∧
        NativeEstimates V ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
          (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
          V.toHistory.activeStage t ≠ 0 →
          ∀ y : (V.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (L : RetainedCoreHistory.{u})
      (IL : InitialIdentification (K.stage (Fin.last K.eventCount))
        (K.initialMetric (Fin.last K.eventCount)) L.toHistory)
      (pF : CutoffParameters)
      (native : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pF)
      (hwin : ∀ i b, ((native i).static b).hasLinkedCanonicalWindow)
      (_hrecK : RecordHypFar (5 / 4) L native)
      (hDK : pK.modelRadius ≤ pF.modelRadius)
      (hmK : pK.modelOrder ≤ pF.modelOrder)
      (haccK : pF.modelAccuracy ≤ pK.modelAccuracy)
      (hDH : pH.modelRadius ≤ pF.modelRadius)
      (hmH : pH.modelOrder ≤ pF.modelOrder)
      (haccH : pF.modelAccuracy ≤ pH.modelAccuracy)
      (hDNew : pNew.modelRadius ≤ pF.modelRadius)
      (hmNew : pNew.modelOrder ≤ pF.modelOrder)
      (haccNew : pF.modelAccuracy ≤ pNew.modelAccuracy),
      let a := K.time (Fin.last K.eventCount)
      let b := H.time (Fin.last H.eventCount)
      let pCK := pF.withModelWindow pK.modelRadius pK.modelOrder pK.modelAccuracy
        pK.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccK)
      let coarseK := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pK.modelRadius_pos hDK hmK haccK
      let qK := pK.spliceAfter (translate_cutoff_parameters pCK a) K.horizon
      let pCH := pF.withModelWindow pH.modelRadius pH.modelOrder pH.modelAccuracy
        pH.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccH)
      let coarseH := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pH.modelRadius_pos hDH hmH haccH
      let qH := pH.spliceAfter (translate_cutoff_parameters pCH b) H.horizon
      let pReserve := pF.withModelWindow pNew.modelRadius pNew.modelOrder pNew.modelAccuracy
        pNew.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccNew)
      let reserved : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pReserve :=
        fun i => (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pNew.modelRadius_pos hDNew hmNew haccNew
      ∃ (Kplus : RetainedCoreHistory.{u}) (IKplus : InitialIdentification PK gK Kplus.toHistory)
        (AK : AffineEventPrefix L Kplus a K.eventCount (Fin.last L.eventCount))
        (IoldK : RawInitialPrefix K Kplus)
        (joinedK : ∀ i : Fin Kplus.eventCount, GeometricCutoffRecord Kplus.toHistory i qK)
        (J : RetainedCoreHistory.{u}) (IJ : InitialIdentification P g J.toHistory)
        (AJ : AffineEventPrefix L J b H.eventCount (Fin.last L.eventCount))
        (IoldH : RawInitialPrefix H J)
        (joinedH : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i qH)
        (hKhor : Kplus.horizon = L.horizon + a) (hJhor : J.horizon = L.horizon + b),
        (InitialIdentification.atZero (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount))).IsPrefixOf IL ∧
        L.horizon = B - a ∧ Kplus.horizon = B ∧ J.horizon = B + c ∧
        IK.IsPrefixOf IKplus ∧ IH.IsPrefixOf IJ ∧
        certificate L ∧ HistoryEventControl L ∧ HistoryEventControl Kplus ∧ HistoryEventControl J ∧
        L.IsCanonicalCutoffRecordFamily pNew δNew ρNew reserved ∧
        Kplus.IsCanonicalCutoffRecordFamily pOld δOld ρOld joinedK ∧
        L.NoncollapsedBefore κNew ε L.horizon ∧
        Kplus.NoncollapsedBefore κOld ε Kplus.horizon ∧
        J.NoncollapsedBefore κJ ε J.horizon ∧
        pF.fixed = fixed ∧ pF.recenterConstant = recenter ∧
        pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
        (∀ i : Fin L.eventCount,
          pF.delta (L.time i.succ) ≤ δcut ∧ pF.neckRadius (L.time i.succ) ≤ min r ρcut) ∧
        (∀ t : ℝ, HEq (Kplus.toHistory.stageMetric (Fin.last Kplus.eventCount) (t + a))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + b))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, t ≤ K.horizon → qK.delta t = pK.delta t ∧
          qK.neckRadius t = pK.neckRadius t ∧ qK.protectedRadius t = pK.protectedRadius t) ∧
        (∀ t : ℝ, t ≤ H.horizon → qH.delta t = pH.delta t ∧
          qH.neckRadius t = pH.neckRadius t ∧ qH.protectedRadius t = pH.protectedRadius t) ∧
        (∀ i b, ((joinedH i).static b).hasCanonicalWindow) ∧
        (∀ i : Fin K.eventCount,
          HEq (joinedK (i.castLE IoldK.count_le)).nominalRadius (recordsK i).nominalRadius ∧
          HEq (joinedK (i.castLE IoldK.count_le)).delta (recordsK i).delta ∧
          HEq (joinedK (i.castLE IoldK.count_le)).order (recordsK i).order ∧
          HEq (joinedK (i.castLE IoldK.count_le)).neck (recordsK i).neck ∧
          HEq (joinedK (i.castLE IoldK.count_le)).static (recordsK i).static) ∧
        (∀ i : Fin H.eventCount,
          HEq (joinedH (i.castLE IoldH.count_le)).nominalRadius (recordsH i).nominalRadius ∧
          HEq (joinedH (i.castLE IoldH.count_le)).delta (recordsH i).delta ∧
          HEq (joinedH (i.castLE IoldH.count_le)).order (recordsH i).order ∧
          HEq (joinedH (i.castLE IoldH.count_le)).neck (recordsH i).neck ∧
          HEq (joinedH (i.castLE IoldH.count_le)).static (recordsH i).static) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedK (AK.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedK (AK.eventIndex i)).delta (native i).delta ∧
          HEq (joinedK (AK.eventIndex i)).order (native i).order ∧
          HEq (joinedK (AK.eventIndex i)).neck (native i).neck ∧
          HEq (joinedK (AK.eventIndex i)).static
            (fun b => translate_presented_static_cap (L.coreEvent i) a ((coarseK i).static b))) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedH (AJ.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedH (AJ.eventIndex i)).delta (native i).delta ∧
          HEq (joinedH (AJ.eventIndex i)).order (native i).order ∧
          HEq (joinedH (AJ.eventIndex i)).neck (native i).neck ∧
          HEq (joinedH (AJ.eventIndex i)).static
            (fun z => translate_presented_static_cap (L.coreEvent i) b ((coarseH i).static z))) ∧
        (∀ t : Icc (0 : ℝ) L.horizon,
          J.toHistory.stageAt (AJ.shiftTime hJhor t) =
            Kplus.toHistory.stageAt (AK.shiftTime hKhor t) ∧
          HEq (J.toHistory.stageMetric (J.toHistory.activeStage (AJ.shiftTime hJhor t))
              (AJ.shiftTime hJhor t))
            (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage (AK.shiftTime hKhor t))
              (AK.shiftTime hKhor t))) ∧
        NativeEstimates Kplus ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) Kplus.toHistory.horizon,
          (t : ℝ) < Kplus.horizon →
          Kplus.time (Kplus.toHistory.activeStage t) = (t : ℝ) →
          Kplus.toHistory.activeStage t ≠ 0 →
          ∀ y : (Kplus.toHistory.stageAt t).Carrier,
            QbirthOld < metricScalarAt (Kplus.initialMetric (Kplus.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (Kplus.initialMetric (Kplus.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        NativeEstimates L ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) L.toHistory.horizon,
          (t : ℝ) < L.horizon → L.time (L.toHistory.activeStage t) = (t : ℝ) →
          L.toHistory.activeStage t ≠ 0 →
          ∀ y : (L.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (L.initialMetric (L.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (L.initialMetric (L.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        (∀ (T : Icc (0 : ℝ) J.horizon) (_hbuffer : (T : ℝ) < J.horizon)
          (t : Icc (0 : ℝ) (J.restrict T).horizon), b ≤ (t : ℝ) →
          ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
            QallOld < metricScalarAt
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) x →
            ∃ W : SpatialCanonicalWitness
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
              W.capTubeHasNeckChart ε) ∧
        ∃ (T : Icc (0 : ℝ) J.horizon)
          (hHT : H.horizon < (T : ℝ)) (_hbuffer : (T : ℝ) < J.horizon),
          (T : ℝ) = (H.horizon + J.horizon) / 2 ∧
          0 < (T : ℝ) - H.horizon ∧ 0 < J.horizon - (T : ℝ) ∧
          let O := J.restrict T
          let IO : InitialIdentification P g O.toHistory := IJ.restrict T
          IO.IsPrefixOf IJ ∧ O.horizon = (T : ℝ) ∧
          (∀ t : Icc (0 : ℝ) O.horizon,
            HEq (O.toHistory.stageMetric (O.toHistory.activeStage t) t)
              (J.toHistory.stageMetric
                (J.toHistory.activeStage
                  ⟨(t : ℝ), t.property.1, t.property.2.trans T.property.2⟩) t)) ∧
          let spatialAt : Icc (0 : ℝ) O.horizon → Prop := fun t =>
            ∀ x : (O.toHistory.stageAt t).Carrier,
              QallOld < metricScalarAt
                (O.toHistory.stageMetric (O.toHistory.activeStage t) t) x →
              ∃ W : SpatialCanonicalWitness
                (O.toHistory.stageMetric (O.toHistory.activeStage t) t)
                ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
                W.capTubeHasNeckChart ε
          let tSeam : Icc (0 : ℝ) O.horizon :=
            ⟨b, H.toHistory.time_nonneg _, H.time_le_horizon.trans hHT.le⟩
          let tOld : Icc (0 : ℝ) O.horizon := ⟨H.horizon, H.horizon_nonneg, hHT.le⟩
          spatialAt tSeam ∧ spatialAt tOld := by
  obtain ⟨pNew, δNew, ρNew, εNew, κNewClass, κNew, qNew, qsNew, QzeroNew, QbirthNew, QallNew, r, κJ, preparedData⟩ :=
    exists_prepared_two_overlap_extension_with_closed_birth_with_native_certificate_with_reserve_quality
      Dstar εReserve hDstar hεReserve certificate fixed recenter prepareClass
      ε C1 C2 C1s C2s Cs τmin Cbirth Ctime Cgrad hε hstr analytic
      P g H IH pH recordsH hfixedH hrcH hcapH hcontrolH hwinH κH hκH hncH
      PK gK K IK pOld δOld ρOld B εOld κClass κOld qOld qsOld QbirthOld hQbirthOld
      pK recordsK hclassK hfixedOld hrcOld hcontrolK oldExtension oldControl
      c offset Aold hHhor hKB Bfuture R hBfuture hR
  have hDReserve := preparedData.1
  have preparedDataTail1 := preparedData.2
  have hAccuracyReserve := preparedDataTail1.1
  have preparedDataTail2 := preparedDataTail1.2
  have hOrderReserve := preparedDataTail2.1
  have preparedDataTail3 := preparedDataTail2.2
  have hRadiusReserve := preparedDataTail3.1
  have preparedDataTail4 := preparedDataTail3.2
  have hStrongNew := preparedDataTail4.1
  have preparedDataTail5 := preparedDataTail4.2
  have hfixedNew := preparedDataTail5.1
  have preparedDataTail6 := preparedDataTail5.2
  have hrcNew := preparedDataTail6.1
  have preparedDataTail7 := preparedDataTail6.2
  have hδNew := preparedDataTail7.1
  have preparedDataTail8 := preparedDataTail7.2
  have hρNew := preparedDataTail8.1
  have preparedDataTail9 := preparedDataTail8.2
  have hεNew := preparedDataTail9.1
  have preparedDataTail10 := preparedDataTail9.2
  have hεNew11 := preparedDataTail10.1
  have preparedDataTail11 := preparedDataTail10.2
  have hκNewClass := preparedDataTail11.1
  have preparedDataTail12 := preparedDataTail11.2
  have hκNew := preparedDataTail12.1
  have preparedDataTail13 := preparedDataTail12.2
  have hqNew := preparedDataTail13.1
  have preparedDataTail14 := preparedDataTail13.2
  have hqsNew := preparedDataTail14.1
  have preparedDataTail15 := preparedDataTail14.2
  have hqsNewC := preparedDataTail15.1
  have preparedDataTail16 := preparedDataTail15.2
  have hQzeroNew := preparedDataTail16.1
  have preparedDataTail17 := preparedDataTail16.2
  have hQbirthNew := preparedDataTail17.1
  have preparedDataTail18 := preparedDataTail17.2
  have hQallNew := preparedDataTail18.1
  have preparedDataTail19 := preparedDataTail18.2
  have hQallNewPos := preparedDataTail19.1
  have preparedDataTail20 := preparedDataTail19.2
  have hr := preparedDataTail20.1
  have preparedDataTail21 := preparedDataTail20.2
  have hrR := preparedDataTail21.1
  have preparedDataTail22 := preparedDataTail21.2
  have hQallr := preparedDataTail22.1
  have preparedDataTail23 := preparedDataTail22.2
  have hκJ := preparedDataTail23.1
  have preparedDataTail24 := preparedDataTail23.2
  have hcapNew := preparedDataTail24.1
  have preparedDataTail25 := preparedDataTail24.2
  have hrecNew := preparedDataTail25.1
  have preparedDataTail26 := preparedDataTail25.2
  have zeroNew := preparedDataTail26.1
  have preparedDataTail27 := preparedDataTail26.2
  have newExtension := preparedDataTail27.1
  have preparedDataTail28 := preparedDataTail27.2
  have newControl := preparedDataTail28.1
  have preparedDataTail29 := preparedDataTail28.2
  have make := preparedDataTail29
  refine ⟨pNew, δNew, ρNew, εNew, κNewClass, κNew, qNew, qsNew,
    QzeroNew, QbirthNew, QallNew, r, κJ,
    hDReserve, hAccuracyReserve, hOrderReserve, hRadiusReserve, hStrongNew, hfixedNew, hrcNew,
    hδNew, hρNew, hεNew, hεNew11, hκNewClass, hκNew, hqNew, hqsNew, hqsNewC,
    hQzeroNew, hQbirthNew, hQallNew, hQallNewPos, hr, hrR, hQallr, hκJ,
    hcapNew, hrecNew, zeroNew, newExtension, newControl, ?_⟩
  intro δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  obtain ⟨L, IL, pF, native, hwin, hrecK, hDK, hmK, haccK, hDH, hmH, haccH, hDNew, hmNew, haccNew, Kplus, IKplus, AK, IoldK, joinedK, J, IJ, AJ, IoldH, joinedH, hKhor, hJhor, joinedData⟩ :=
    make δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  have hIL := joinedData.1
  have joinedDataTail1 := joinedData.2
  have hLB := joinedDataTail1.1
  have joinedDataTail2 := joinedDataTail1.2
  have hKplusB := joinedDataTail2.1
  have joinedDataTail3 := joinedDataTail2.2
  have hJB := joinedDataTail3.1
  have joinedDataTail4 := joinedDataTail3.2
  have hIKplus := joinedDataTail4.1
  have joinedDataTail5 := joinedDataTail4.2
  have hIJ := joinedDataTail5.1
  have joinedDataTail6 := joinedDataTail5.2
  have hcertificateL := joinedDataTail6.1
  have joinedDataTail7 := joinedDataTail6.2
  have hcontrolL := joinedDataTail7.1
  have joinedDataTail8 := joinedDataTail7.2
  have hcontrolKplus := joinedDataTail8.1
  have joinedDataTail9 := joinedDataTail8.2
  have hcontrolJ := joinedDataTail9.1
  have joinedDataTail10 := joinedDataTail9.2
  have hclassNew := joinedDataTail10.1
  have joinedDataTail11 := joinedDataTail10.2
  have hclassKplus := joinedDataTail11.1
  have joinedDataTail12 := joinedDataTail11.2
  have hncL := joinedDataTail12.1
  have joinedDataTail13 := joinedDataTail12.2
  have hncKplus := joinedDataTail13.1
  have joinedDataTail14 := joinedDataTail13.2
  have hncJ := joinedDataTail14.1
  have joinedDataTail15 := joinedDataTail14.2
  have hfixedFine := joinedDataTail15.1
  have joinedDataTail16 := joinedDataTail15.2
  have hrcFine := joinedDataTail16.1
  have joinedDataTail17 := joinedDataTail16.2
  have haccFine := joinedDataTail17.1
  have joinedDataTail18 := joinedDataTail17.2
  have hradFine := joinedDataTail18.1
  have joinedDataTail19 := joinedDataTail18.2
  have horderFine := joinedDataTail19.1
  have joinedDataTail20 := joinedDataTail19.2
  have hfine := joinedDataTail20.1
  have joinedDataTail21 := joinedDataTail20.2
  have hfinalKplus := joinedDataTail21.1
  have joinedDataTail22 := joinedDataTail21.2
  have hfinalJ := joinedDataTail22.1
  have joinedDataTail23 := joinedDataTail22.2
  have hpastK := joinedDataTail23.1
  have joinedDataTail24 := joinedDataTail23.2
  have hpastH := joinedDataTail24.1
  have joinedDataTail25 := joinedDataTail24.2
  have hwinJ := joinedDataTail25.1
  have joinedDataTail26 := joinedDataTail25.2
  have hOldK := joinedDataTail26.1
  have joinedDataTail27 := joinedDataTail26.2
  have hOldH := joinedDataTail27.1
  have joinedDataTail28 := joinedDataTail27.2
  have hTailK := joinedDataTail28.1
  have joinedDataTail29 := joinedDataTail28.2
  have hTailH := joinedDataTail29.1
  have joinedDataTail30 := joinedDataTail29.2
  have hsame := joinedDataTail30.1
  have joinedDataTail31 := joinedDataTail30.2
  have hestKplus := joinedDataTail31.1
  have joinedDataTail32 := joinedDataTail31.2
  have hbirthKplus := joinedDataTail32.1
  have joinedDataTail33 := joinedDataTail32.2
  have hestL := joinedDataTail33.1
  have joinedDataTail34 := joinedDataTail33.2
  have hbirthL := joinedDataTail34.1
  have joinedDataTail35 := joinedDataTail34.2
  have hqsBirthOld : qsOld ≤ QbirthOld :=
    (le_max_right qOld qsOld).trans ((le_max_right 1 (max qOld qsOld)).trans hQbirthOld)
  have closed := exists_spatialCanonicalWitness_on_buffered_same_tail_observation_with_closed_seam
    AK AJ hKhor hJhor hfinalKplus hfinalJ PK gK IKplus
    hestKplus hqsBirthOld hbirthKplus hZeroOld hQallOld
  have hHJ : H.horizon < J.horizon := by
    rw [hHhor, hJB]
    exact add_lt_add_of_lt_of_le hKB le_rfl
  let T : Icc (0 : ℝ) J.horizon :=
    ⟨(H.horizon + J.horizon) / 2,
      by linarith only [H.horizon_nonneg, hHJ], by linarith only [hHJ]⟩
  have hHT : H.horizon < (T : ℝ) := by
    change H.horizon < (H.horizon + J.horizon) / 2
    linarith only [hHJ]
  have hbuffer : (T : ℝ) < J.horizon := by
    change (H.horizon + J.horizon) / 2 < J.horizon
    linarith only [hHJ]
  refine ⟨L, IL, pF, native, hwin, hrecK, hDK, hmK, haccK, hDH, hmH, haccH,
    hDNew, hmNew, haccNew, Kplus, IKplus, AK, IoldK, joinedK,
    J, IJ, AJ, IoldH, joinedH, hKhor, hJhor, hIL, hLB, hKplusB, hJB,
    hIKplus, hIJ, hcertificateL, hcontrolL, hcontrolKplus, hcontrolJ, hclassNew, hclassKplus,
    hncL, hncKplus, hncJ, hfixedFine, hrcFine, haccFine, hradFine, horderFine,
    hfine, hfinalKplus, hfinalJ, hpastK, hpastH, hwinJ,
    hOldK, hOldH, hTailK, hTailH, hsame, hestKplus, hbirthKplus, hestL, hbirthL,
    closed, T, hHT, hbuffer, rfl, sub_pos.mpr hHT, sub_pos.mpr hbuffer,
    IJ.restrict_isPrefixOf T, rfl, ?_, ?_⟩
  · intro t
    exact J.toHistory.restrict_sliceMetric T t
  · dsimp only
    constructor
    · exact closed T hbuffer
        ⟨H.time (Fin.last H.eventCount), H.toHistory.time_nonneg _,
          H.time_le_horizon.trans hHT.le⟩ le_rfl
    · exact closed T hbuffer ⟨H.horizon, H.horizon_nonneg, hHT.le⟩ H.time_le_horizon

private theorem exists_prepared_two_overlap_extension_with_closed_seam_with_native_certificate
    (certificate : RetainedCoreHistory.{u} → Prop)
    (fixed : StaticCapScaffold) (recenter : ℝ)
    (prepareClass : PreparedClassProviderWithNative certificate fixed recenter)
    (ε C1 C2 C1s C2s Cs τmin Cbirth : ℝ) (Ctime Cgrad : ℝ≥0) (hε : 0 < ε)
    (hstr : 1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 0 < τmin ∧ ε ≤ εStrong.{u})
    (analytic :
      ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ ε K.horizon →
        NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
    (pH : CutoffParameters)
    (recordsH : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH)
    (hfixedH : pH.fixed = fixed) (hrcH : pH.recenterConstant = recenter)
    (hcapH : StandardCap.transitionEnd < pH.modelRadius + 1)
    (hcontrolH : HistoryEventControl H)
    (hwinH : ∀ i b, ((recordsH i).static b).hasCanonicalWindow)
    (κH : ℝ) (hκH : 0 < κH) (hncH : H.NoncollapsedBefore κH ε H.horizon)
    (PK : OrientedThreeStage.{u}) (gK : PK.Metric)
    (K : RetainedCoreHistory.{u}) (IK : InitialIdentification PK gK K.toHistory)
    (pOld : CutoffParameters) (δOld ρOld B εOld κClass κOld qOld qsOld QbirthOld QzeroOld QallOld : ℝ)
    (hQbirthOld : max 1 (max qOld qsOld) ≤ QbirthOld)
    (pK : CutoffParameters)
    (recordsK : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pK)
    (hclassK : K.IsCanonicalCutoffRecordFamily pOld δOld ρOld recordsK)
    (hfixedOld : pOld.fixed = fixed) (hrcOld : pOld.recenterConstant = recenter)
    (hcontrolK : HistoryEventControl K)
    (oldExtension : PreparedGeometricObservationExtensionWithNative certificate PK gK B εOld κClass pOld δOld ρOld)
    (oldControl : ∀ (V : RetainedCoreHistory.{u})
      (_IV : InitialIdentification PK gK V.toHistory) (pV : CutoffParameters)
      (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
      V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily pOld δOld ρOld records →
      V.NoncollapsedBefore κOld ε V.horizon ∧
      NativeEstimates V ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
      ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
        (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
        V.toHistory.activeStage t ≠ 0 →
        ∀ y : (V.toHistory.stageAt t).Carrier,
          QbirthOld < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
          ∃ W : SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
            ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (hZeroOld : ∀ (V : ObservedHistory.{u}), InitialIdentification PK gK V →
      ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < QzeroOld)
    (hQallOld : QallOld = max QbirthOld QzeroOld)
    (c : ℝ) (offset : ℕ)
    (Aold : AffineEventPrefix K H c offset (Fin.last K.eventCount))
    (hHhor : H.horizon = K.horizon + c) (hKB : K.horizon < B)
    (Bfuture R : ℝ) (hBfuture : B < Bfuture) (hR : 0 < R) :
    ∃ (pNew : CutoffParameters)
      (δNew ρNew εNew κNewClass κNew qNew qsNew QzeroNew QbirthNew QallNew r κJ : ℝ),
      pNew.fixed = fixed ∧ pNew.recenterConstant = recenter ∧
      0 < δNew ∧ 0 < ρNew ∧ 0 < εNew ∧ εNew < 1 / 11 ∧
      0 < κNewClass ∧ 0 < κNew ∧ 0 < qNew ∧ qNew ≤ qsNew ∧ qsNew ≤ Cs * qNew ∧
      0 < QzeroNew ∧ max 1 (max qNew qsNew) ≤ QbirthNew ∧
      QallNew = max QbirthNew QzeroNew ∧ 0 < QallNew ∧
      0 < r ∧ r ≤ R ∧ QallNew ≤ (r ^ 2)⁻¹ ∧ 0 < κJ ∧
      StandardCap.transitionEnd < pNew.modelRadius + 1 ∧
      pNew.recenterConstant * δNew ≤ 1 / 2 ∧
      (∀ (V : ObservedHistory.{u}),
        InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V →
        ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < QzeroNew) ∧
      PreparedGeometricObservationExtensionWithNative certificate
        (K.stage (Fin.last K.eventCount)) (K.initialMetric (Fin.last K.eventCount))
        (Bfuture - K.time (Fin.last K.eventCount)) εNew κNewClass pNew δNew ρNew ∧
      (∀ (V : RetainedCoreHistory.{u})
        (_IV : InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V.toHistory)
        (pV : CutoffParameters)
        (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
        V.horizon ≤ Bfuture - K.time (Fin.last K.eventCount) →
        V.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
        V.NoncollapsedBefore κNew ε V.horizon ∧
        NativeEstimates V ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
          (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
          V.toHistory.activeStage t ≠ 0 →
          ∀ y : (V.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (L : RetainedCoreHistory.{u})
      (IL : InitialIdentification (K.stage (Fin.last K.eventCount))
        (K.initialMetric (Fin.last K.eventCount)) L.toHistory)
      (pF : CutoffParameters)
      (native : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pF)
      (hwin : ∀ i b, ((native i).static b).hasLinkedCanonicalWindow)
      (_hrecK : RecordHypFar (5 / 4) L native)
      (hDK : pK.modelRadius ≤ pF.modelRadius)
      (hmK : pK.modelOrder ≤ pF.modelOrder)
      (haccK : pF.modelAccuracy ≤ pK.modelAccuracy)
      (hDH : pH.modelRadius ≤ pF.modelRadius)
      (hmH : pH.modelOrder ≤ pF.modelOrder)
      (haccH : pF.modelAccuracy ≤ pH.modelAccuracy)
      (hDNew : pNew.modelRadius ≤ pF.modelRadius)
      (hmNew : pNew.modelOrder ≤ pF.modelOrder)
      (haccNew : pF.modelAccuracy ≤ pNew.modelAccuracy),
      let a := K.time (Fin.last K.eventCount)
      let b := H.time (Fin.last H.eventCount)
      let pCK := pF.withModelWindow pK.modelRadius pK.modelOrder pK.modelAccuracy
        pK.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccK)
      let coarseK := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pK.modelRadius_pos hDK hmK haccK
      let qK := pK.spliceAfter (translate_cutoff_parameters pCK a) K.horizon
      let pCH := pF.withModelWindow pH.modelRadius pH.modelOrder pH.modelAccuracy
        pH.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccH)
      let coarseH := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pH.modelRadius_pos hDH hmH haccH
      let qH := pH.spliceAfter (translate_cutoff_parameters pCH b) H.horizon
      let pReserve := pF.withModelWindow pNew.modelRadius pNew.modelOrder pNew.modelAccuracy
        pNew.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccNew)
      let reserved : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pReserve :=
        fun i => (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pNew.modelRadius_pos hDNew hmNew haccNew
      ∃ (Kplus : RetainedCoreHistory.{u}) (IKplus : InitialIdentification PK gK Kplus.toHistory)
        (AK : AffineEventPrefix L Kplus a K.eventCount (Fin.last L.eventCount))
        (IoldK : RawInitialPrefix K Kplus)
        (joinedK : ∀ i : Fin Kplus.eventCount, GeometricCutoffRecord Kplus.toHistory i qK)
        (J : RetainedCoreHistory.{u}) (IJ : InitialIdentification P g J.toHistory)
        (AJ : AffineEventPrefix L J b H.eventCount (Fin.last L.eventCount))
        (IoldH : RawInitialPrefix H J)
        (joinedH : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i qH)
        (hKhor : Kplus.horizon = L.horizon + a) (hJhor : J.horizon = L.horizon + b),
        (InitialIdentification.atZero (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount))).IsPrefixOf IL ∧
        L.horizon = B - a ∧ Kplus.horizon = B ∧ J.horizon = B + c ∧
        IK.IsPrefixOf IKplus ∧ IH.IsPrefixOf IJ ∧
        certificate L ∧ HistoryEventControl L ∧ HistoryEventControl Kplus ∧ HistoryEventControl J ∧
        L.IsCanonicalCutoffRecordFamily pNew δNew ρNew reserved ∧
        Kplus.IsCanonicalCutoffRecordFamily pOld δOld ρOld joinedK ∧
        L.NoncollapsedBefore κNew ε L.horizon ∧
        Kplus.NoncollapsedBefore κOld ε Kplus.horizon ∧
        J.NoncollapsedBefore κJ ε J.horizon ∧
        pF.fixed = fixed ∧ pF.recenterConstant = recenter ∧
        pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
        (∀ i : Fin L.eventCount,
          pF.delta (L.time i.succ) ≤ δcut ∧ pF.neckRadius (L.time i.succ) ≤ min r ρcut) ∧
        (∀ t : ℝ, HEq (Kplus.toHistory.stageMetric (Fin.last Kplus.eventCount) (t + a))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + b))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, t ≤ K.horizon → qK.delta t = pK.delta t ∧
          qK.neckRadius t = pK.neckRadius t ∧ qK.protectedRadius t = pK.protectedRadius t) ∧
        (∀ t : ℝ, t ≤ H.horizon → qH.delta t = pH.delta t ∧
          qH.neckRadius t = pH.neckRadius t ∧ qH.protectedRadius t = pH.protectedRadius t) ∧
        (∀ i b, ((joinedH i).static b).hasCanonicalWindow) ∧
        (∀ i : Fin K.eventCount,
          HEq (joinedK (i.castLE IoldK.count_le)).nominalRadius (recordsK i).nominalRadius ∧
          HEq (joinedK (i.castLE IoldK.count_le)).delta (recordsK i).delta ∧
          HEq (joinedK (i.castLE IoldK.count_le)).order (recordsK i).order ∧
          HEq (joinedK (i.castLE IoldK.count_le)).neck (recordsK i).neck ∧
          HEq (joinedK (i.castLE IoldK.count_le)).static (recordsK i).static) ∧
        (∀ i : Fin H.eventCount,
          HEq (joinedH (i.castLE IoldH.count_le)).nominalRadius (recordsH i).nominalRadius ∧
          HEq (joinedH (i.castLE IoldH.count_le)).delta (recordsH i).delta ∧
          HEq (joinedH (i.castLE IoldH.count_le)).order (recordsH i).order ∧
          HEq (joinedH (i.castLE IoldH.count_le)).neck (recordsH i).neck ∧
          HEq (joinedH (i.castLE IoldH.count_le)).static (recordsH i).static) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedK (AK.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedK (AK.eventIndex i)).delta (native i).delta ∧
          HEq (joinedK (AK.eventIndex i)).order (native i).order ∧
          HEq (joinedK (AK.eventIndex i)).neck (native i).neck ∧
          HEq (joinedK (AK.eventIndex i)).static
            (fun b => translate_presented_static_cap (L.coreEvent i) a ((coarseK i).static b))) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedH (AJ.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedH (AJ.eventIndex i)).delta (native i).delta ∧
          HEq (joinedH (AJ.eventIndex i)).order (native i).order ∧
          HEq (joinedH (AJ.eventIndex i)).neck (native i).neck ∧
          HEq (joinedH (AJ.eventIndex i)).static
            (fun z => translate_presented_static_cap (L.coreEvent i) b ((coarseH i).static z))) ∧
        (∀ t : Icc (0 : ℝ) L.horizon,
          J.toHistory.stageAt (AJ.shiftTime hJhor t) =
            Kplus.toHistory.stageAt (AK.shiftTime hKhor t) ∧
          HEq (J.toHistory.stageMetric (J.toHistory.activeStage (AJ.shiftTime hJhor t))
              (AJ.shiftTime hJhor t))
            (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage (AK.shiftTime hKhor t))
              (AK.shiftTime hKhor t))) ∧
        NativeEstimates Kplus ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) Kplus.toHistory.horizon,
          (t : ℝ) < Kplus.horizon →
          Kplus.time (Kplus.toHistory.activeStage t) = (t : ℝ) →
          Kplus.toHistory.activeStage t ≠ 0 →
          ∀ y : (Kplus.toHistory.stageAt t).Carrier,
            QbirthOld < metricScalarAt (Kplus.initialMetric (Kplus.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (Kplus.initialMetric (Kplus.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        NativeEstimates L ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) L.toHistory.horizon,
          (t : ℝ) < L.horizon → L.time (L.toHistory.activeStage t) = (t : ℝ) →
          L.toHistory.activeStage t ≠ 0 →
          ∀ y : (L.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (L.initialMetric (L.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (L.initialMetric (L.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        (∀ (T : Icc (0 : ℝ) J.horizon) (_hbuffer : (T : ℝ) < J.horizon)
          (t : Icc (0 : ℝ) (J.restrict T).horizon), b ≤ (t : ℝ) →
          ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
            QallOld < metricScalarAt
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) x →
            ∃ W : SpatialCanonicalWitness
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
              W.capTubeHasNeckChart ε) ∧
        ∃ (T : Icc (0 : ℝ) J.horizon)
          (hHT : H.horizon < (T : ℝ)) (_hbuffer : (T : ℝ) < J.horizon),
          (T : ℝ) = (H.horizon + J.horizon) / 2 ∧
          0 < (T : ℝ) - H.horizon ∧ 0 < J.horizon - (T : ℝ) ∧
          let O := J.restrict T
          let IO : InitialIdentification P g O.toHistory := IJ.restrict T
          IO.IsPrefixOf IJ ∧ O.horizon = (T : ℝ) ∧
          (∀ t : Icc (0 : ℝ) O.horizon,
            HEq (O.toHistory.stageMetric (O.toHistory.activeStage t) t)
              (J.toHistory.stageMetric
                (J.toHistory.activeStage
                  ⟨(t : ℝ), t.property.1, t.property.2.trans T.property.2⟩) t)) ∧
          let spatialAt : Icc (0 : ℝ) O.horizon → Prop := fun t =>
            ∀ x : (O.toHistory.stageAt t).Carrier,
              QallOld < metricScalarAt
                (O.toHistory.stageMetric (O.toHistory.activeStage t) t) x →
              ∃ W : SpatialCanonicalWitness
                (O.toHistory.stageMetric (O.toHistory.activeStage t) t)
                ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
                W.capTubeHasNeckChart ε
          let tSeam : Icc (0 : ℝ) O.horizon :=
            ⟨b, H.toHistory.time_nonneg _, H.time_le_horizon.trans hHT.le⟩
          let tOld : Icc (0 : ℝ) O.horizon := ⟨H.horizon, H.horizon_nonneg, hHT.le⟩
          spatialAt tSeam ∧ spatialAt tOld := by
  obtain ⟨pNew, δNew, ρNew, εNew, κNewClass, κNew, qNew, qsNew, QzeroNew, QbirthNew, QallNew, r, κJ, reserveData⟩ :=
    exists_prepared_two_overlap_extension_with_closed_seam_with_native_certificate_with_reserve_quality
      1 1 one_pos one_pos
      certificate fixed recenter prepareClass
      ε C1 C2 C1s C2s Cs τmin Cbirth Ctime Cgrad hε hstr analytic
      P g H IH pH recordsH hfixedH hrcH hcapH hcontrolH hwinH κH hκH hncH
      PK gK K IK pOld δOld ρOld B εOld κClass κOld qOld qsOld
      QbirthOld QzeroOld QallOld hQbirthOld
      pK recordsK hclassK hfixedOld hrcOld hcontrolK oldExtension oldControl
      hZeroOld hQallOld c offset Aold hHhor hKB Bfuture R hBfuture hR
  have reserveDataTail1 := reserveData.2
  have reserveDataTail2 := reserveDataTail1.2
  have reserveDataTail3 := reserveDataTail2.2
  have reserveDataTail4 := reserveDataTail3.2
  have reserveDataTail5 := reserveDataTail4.2
  have hOld := reserveDataTail5
  exact ⟨pNew, δNew, ρNew, εNew, κNewClass, κNew, qNew, qsNew,
    QzeroNew, QbirthNew, QallNew, r, κJ, hOld⟩

theorem exists_prepared_two_overlap_extension_with_closed_seam
    (fixed : StaticCapScaffold) (recenter : ℝ)
    (prepareClass :
      ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
      ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
      ∀ (δcap ρcap εcapRequest DcapRequest : ℝ) (mcapRequest : ℕ),
        0 < δcap → 0 < ρcap → 0 < εcapRequest → 0 < DcapRequest →
      ∃ (p₀ : CutoffParameters) (δb ρb : ℝ),
        p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
        0 < δb ∧ δb ≤ δcap ∧ 0 < ρb ∧ ρb ≤ ρcap ∧
        p₀.modelAccuracy ≤ εcapRequest ∧ DcapRequest ≤ p₀.modelRadius ∧
        mcapRequest ≤ p₀.modelOrder ∧
        StandardCap.transitionEnd < p₀.modelRadius + 1 ∧
        p₀.recenterConstant * δb ≤ 1 / 2 ∧
        (∀ (L : RetainedCoreHistory.{u}) (_IL : InitialIdentification P g L.toHistory)
          (pL : CutoffParameters)
          (records : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
          L.horizon ≤ B → L.IsCanonicalCutoffRecordFamily p₀ δb ρb records →
          L.NoncollapsedBefore κ ε L.horizon) ∧
        PreparedGeometricObservationExtension P g B ε κ p₀ δb ρb)
    (ε C1 C2 C1s C2s Cs τmin Cbirth : ℝ) (Ctime Cgrad : ℝ≥0) (hε : 0 < ε)
    (hstr : 1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 0 < τmin ∧ ε ≤ εStrong.{u})
    (analytic :
      ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ ε K.horizon →
        NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
    (pH : CutoffParameters)
    (recordsH : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH)
    (hfixedH : pH.fixed = fixed) (hrcH : pH.recenterConstant = recenter)
    (hcapH : StandardCap.transitionEnd < pH.modelRadius + 1)
    (hcontrolH : HistoryEventControl H)
    (hwinH : ∀ i b, ((recordsH i).static b).hasCanonicalWindow)
    (κH : ℝ) (hκH : 0 < κH) (hncH : H.NoncollapsedBefore κH ε H.horizon)
    (PK : OrientedThreeStage.{u}) (gK : PK.Metric)
    (K : RetainedCoreHistory.{u}) (IK : InitialIdentification PK gK K.toHistory)
    (pOld : CutoffParameters) (δOld ρOld B εOld κClass κOld qOld qsOld QbirthOld QzeroOld QallOld : ℝ)
    (hQbirthOld : max 1 (max qOld qsOld) ≤ QbirthOld)
    (pK : CutoffParameters)
    (recordsK : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pK)
    (hclassK : K.IsCanonicalCutoffRecordFamily pOld δOld ρOld recordsK)
    (hfixedOld : pOld.fixed = fixed) (hrcOld : pOld.recenterConstant = recenter)
    (hcontrolK : HistoryEventControl K)
    (oldExtension : PreparedGeometricObservationExtension PK gK B εOld κClass pOld δOld ρOld)
    (oldControl : ∀ (V : RetainedCoreHistory.{u})
      (_IV : InitialIdentification PK gK V.toHistory) (pV : CutoffParameters)
      (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
      V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily pOld δOld ρOld records →
      V.NoncollapsedBefore κOld ε V.horizon ∧
      NativeEstimates V ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
      ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
        (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
        V.toHistory.activeStage t ≠ 0 →
        ∀ y : (V.toHistory.stageAt t).Carrier,
          QbirthOld < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
          ∃ W : SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
            ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (hZeroOld : ∀ (V : ObservedHistory.{u}), InitialIdentification PK gK V →
      ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < QzeroOld)
    (hQallOld : QallOld = max QbirthOld QzeroOld)
    (c : ℝ) (offset : ℕ)
    (Aold : AffineEventPrefix K H c offset (Fin.last K.eventCount))
    (hHhor : H.horizon = K.horizon + c) (hKB : K.horizon < B)
    (Bfuture R : ℝ) (hBfuture : B < Bfuture) (hR : 0 < R) :
    ∃ (pNew : CutoffParameters)
      (δNew ρNew εNew κNewClass κNew qNew qsNew QzeroNew QbirthNew QallNew r κJ : ℝ),
      pNew.fixed = fixed ∧ pNew.recenterConstant = recenter ∧
      0 < δNew ∧ 0 < ρNew ∧ 0 < εNew ∧ εNew < 1 / 11 ∧
      0 < κNewClass ∧ 0 < κNew ∧ 0 < qNew ∧ qNew ≤ qsNew ∧ qsNew ≤ Cs * qNew ∧
      0 < QzeroNew ∧ max 1 (max qNew qsNew) ≤ QbirthNew ∧
      QallNew = max QbirthNew QzeroNew ∧ 0 < QallNew ∧
      0 < r ∧ r ≤ R ∧ QallNew ≤ (r ^ 2)⁻¹ ∧ 0 < κJ ∧
      StandardCap.transitionEnd < pNew.modelRadius + 1 ∧
      pNew.recenterConstant * δNew ≤ 1 / 2 ∧
      (∀ (V : ObservedHistory.{u}),
        InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V →
        ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < QzeroNew) ∧
      PreparedGeometricObservationExtension
        (K.stage (Fin.last K.eventCount)) (K.initialMetric (Fin.last K.eventCount))
        (Bfuture - K.time (Fin.last K.eventCount)) εNew κNewClass pNew δNew ρNew ∧
      (∀ (V : RetainedCoreHistory.{u})
        (_IV : InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V.toHistory)
        (pV : CutoffParameters)
        (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
        V.horizon ≤ Bfuture - K.time (Fin.last K.eventCount) →
        V.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
        V.NoncollapsedBefore κNew ε V.horizon ∧
        NativeEstimates V ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
          (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
          V.toHistory.activeStage t ≠ 0 →
          ∀ y : (V.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (L : RetainedCoreHistory.{u})
      (IL : InitialIdentification (K.stage (Fin.last K.eventCount))
        (K.initialMetric (Fin.last K.eventCount)) L.toHistory)
      (pF : CutoffParameters)
      (native : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pF)
      (hwin : ∀ i b, ((native i).static b).hasLinkedCanonicalWindow)
      (_hrecK : RecordHypFar (5 / 4) L native)
      (hDK : pK.modelRadius ≤ pF.modelRadius)
      (hmK : pK.modelOrder ≤ pF.modelOrder)
      (haccK : pF.modelAccuracy ≤ pK.modelAccuracy)
      (hDH : pH.modelRadius ≤ pF.modelRadius)
      (hmH : pH.modelOrder ≤ pF.modelOrder)
      (haccH : pF.modelAccuracy ≤ pH.modelAccuracy)
      (hDNew : pNew.modelRadius ≤ pF.modelRadius)
      (hmNew : pNew.modelOrder ≤ pF.modelOrder)
      (haccNew : pF.modelAccuracy ≤ pNew.modelAccuracy),
      let a := K.time (Fin.last K.eventCount)
      let b := H.time (Fin.last H.eventCount)
      let pCK := pF.withModelWindow pK.modelRadius pK.modelOrder pK.modelAccuracy
        pK.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccK)
      let coarseK := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pK.modelRadius_pos hDK hmK haccK
      let qK := pK.spliceAfter (translate_cutoff_parameters pCK a) K.horizon
      let pCH := pF.withModelWindow pH.modelRadius pH.modelOrder pH.modelAccuracy
        pH.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccH)
      let coarseH := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pH.modelRadius_pos hDH hmH haccH
      let qH := pH.spliceAfter (translate_cutoff_parameters pCH b) H.horizon
      let pReserve := pF.withModelWindow pNew.modelRadius pNew.modelOrder pNew.modelAccuracy
        pNew.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccNew)
      let reserved : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pReserve :=
        fun i => (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pNew.modelRadius_pos hDNew hmNew haccNew
      ∃ (Kplus : RetainedCoreHistory.{u}) (IKplus : InitialIdentification PK gK Kplus.toHistory)
        (AK : AffineEventPrefix L Kplus a K.eventCount (Fin.last L.eventCount))
        (IoldK : RawInitialPrefix K Kplus)
        (joinedK : ∀ i : Fin Kplus.eventCount, GeometricCutoffRecord Kplus.toHistory i qK)
        (J : RetainedCoreHistory.{u}) (IJ : InitialIdentification P g J.toHistory)
        (AJ : AffineEventPrefix L J b H.eventCount (Fin.last L.eventCount))
        (IoldH : RawInitialPrefix H J)
        (joinedH : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i qH)
        (hKhor : Kplus.horizon = L.horizon + a) (hJhor : J.horizon = L.horizon + b),
        (InitialIdentification.atZero (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount))).IsPrefixOf IL ∧
        L.horizon = B - a ∧ Kplus.horizon = B ∧ J.horizon = B + c ∧
        IK.IsPrefixOf IKplus ∧ IH.IsPrefixOf IJ ∧
        HistoryEventControl L ∧ HistoryEventControl Kplus ∧ HistoryEventControl J ∧
        L.IsCanonicalCutoffRecordFamily pNew δNew ρNew reserved ∧
        Kplus.IsCanonicalCutoffRecordFamily pOld δOld ρOld joinedK ∧
        L.NoncollapsedBefore κNew ε L.horizon ∧
        Kplus.NoncollapsedBefore κOld ε Kplus.horizon ∧
        J.NoncollapsedBefore κJ ε J.horizon ∧
        pF.fixed = fixed ∧ pF.recenterConstant = recenter ∧
        pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
        (∀ i : Fin L.eventCount,
          pF.delta (L.time i.succ) ≤ δcut ∧ pF.neckRadius (L.time i.succ) ≤ min r ρcut) ∧
        (∀ t : ℝ, HEq (Kplus.toHistory.stageMetric (Fin.last Kplus.eventCount) (t + a))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + b))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, t ≤ K.horizon → qK.delta t = pK.delta t ∧
          qK.neckRadius t = pK.neckRadius t ∧ qK.protectedRadius t = pK.protectedRadius t) ∧
        (∀ t : ℝ, t ≤ H.horizon → qH.delta t = pH.delta t ∧
          qH.neckRadius t = pH.neckRadius t ∧ qH.protectedRadius t = pH.protectedRadius t) ∧
        (∀ i b, ((joinedH i).static b).hasCanonicalWindow) ∧
        (∀ i : Fin K.eventCount,
          HEq (joinedK (i.castLE IoldK.count_le)).nominalRadius (recordsK i).nominalRadius ∧
          HEq (joinedK (i.castLE IoldK.count_le)).delta (recordsK i).delta ∧
          HEq (joinedK (i.castLE IoldK.count_le)).order (recordsK i).order ∧
          HEq (joinedK (i.castLE IoldK.count_le)).neck (recordsK i).neck ∧
          HEq (joinedK (i.castLE IoldK.count_le)).static (recordsK i).static) ∧
        (∀ i : Fin H.eventCount,
          HEq (joinedH (i.castLE IoldH.count_le)).nominalRadius (recordsH i).nominalRadius ∧
          HEq (joinedH (i.castLE IoldH.count_le)).delta (recordsH i).delta ∧
          HEq (joinedH (i.castLE IoldH.count_le)).order (recordsH i).order ∧
          HEq (joinedH (i.castLE IoldH.count_le)).neck (recordsH i).neck ∧
          HEq (joinedH (i.castLE IoldH.count_le)).static (recordsH i).static) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedK (AK.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedK (AK.eventIndex i)).delta (native i).delta ∧
          HEq (joinedK (AK.eventIndex i)).order (native i).order ∧
          HEq (joinedK (AK.eventIndex i)).neck (native i).neck ∧
          HEq (joinedK (AK.eventIndex i)).static
            (fun b => translate_presented_static_cap (L.coreEvent i) a ((coarseK i).static b))) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedH (AJ.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedH (AJ.eventIndex i)).delta (native i).delta ∧
          HEq (joinedH (AJ.eventIndex i)).order (native i).order ∧
          HEq (joinedH (AJ.eventIndex i)).neck (native i).neck ∧
          HEq (joinedH (AJ.eventIndex i)).static
            (fun z => translate_presented_static_cap (L.coreEvent i) b ((coarseH i).static z))) ∧
        (∀ t : Icc (0 : ℝ) L.horizon,
          J.toHistory.stageAt (AJ.shiftTime hJhor t) =
            Kplus.toHistory.stageAt (AK.shiftTime hKhor t) ∧
          HEq (J.toHistory.stageMetric (J.toHistory.activeStage (AJ.shiftTime hJhor t))
              (AJ.shiftTime hJhor t))
            (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage (AK.shiftTime hKhor t))
              (AK.shiftTime hKhor t))) ∧
        NativeEstimates Kplus ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) Kplus.toHistory.horizon,
          (t : ℝ) < Kplus.horizon →
          Kplus.time (Kplus.toHistory.activeStage t) = (t : ℝ) →
          Kplus.toHistory.activeStage t ≠ 0 →
          ∀ y : (Kplus.toHistory.stageAt t).Carrier,
            QbirthOld < metricScalarAt (Kplus.initialMetric (Kplus.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (Kplus.initialMetric (Kplus.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        NativeEstimates L ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) L.toHistory.horizon,
          (t : ℝ) < L.horizon → L.time (L.toHistory.activeStage t) = (t : ℝ) →
          L.toHistory.activeStage t ≠ 0 →
          ∀ y : (L.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (L.initialMetric (L.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (L.initialMetric (L.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        (∀ (T : Icc (0 : ℝ) J.horizon) (_hbuffer : (T : ℝ) < J.horizon)
          (t : Icc (0 : ℝ) (J.restrict T).horizon), b ≤ (t : ℝ) →
          ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
            QallOld < metricScalarAt
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) x →
            ∃ W : SpatialCanonicalWitness
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
              W.capTubeHasNeckChart ε) ∧
        ∃ (T : Icc (0 : ℝ) J.horizon)
          (hHT : H.horizon < (T : ℝ)) (_hbuffer : (T : ℝ) < J.horizon),
          (T : ℝ) = (H.horizon + J.horizon) / 2 ∧
          0 < (T : ℝ) - H.horizon ∧ 0 < J.horizon - (T : ℝ) ∧
          let O := J.restrict T
          let IO : InitialIdentification P g O.toHistory := IJ.restrict T
          IO.IsPrefixOf IJ ∧ O.horizon = (T : ℝ) ∧
          (∀ t : Icc (0 : ℝ) O.horizon,
            HEq (O.toHistory.stageMetric (O.toHistory.activeStage t) t)
              (J.toHistory.stageMetric
                (J.toHistory.activeStage
                  ⟨(t : ℝ), t.property.1, t.property.2.trans T.property.2⟩) t)) ∧
          let spatialAt : Icc (0 : ℝ) O.horizon → Prop := fun t =>
            ∀ x : (O.toHistory.stageAt t).Carrier,
              QallOld < metricScalarAt
                (O.toHistory.stageMetric (O.toHistory.activeStage t) t) x →
              ∃ W : SpatialCanonicalWitness
                (O.toHistory.stageMetric (O.toHistory.activeStage t) t)
                ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
                W.capTubeHasNeckChart ε
          let tSeam : Icc (0 : ℝ) O.horizon :=
            ⟨b, H.toHistory.time_nonneg _, H.time_le_horizon.trans hHT.le⟩
          let tOld : Icc (0 : ℝ) O.horizon := ⟨H.horizon, H.horizon_nonneg, hHT.le⟩
          spatialAt tSeam ∧ spatialAt tOld := by
  have nativeResult :=
    @exists_prepared_two_overlap_extension_with_closed_seam_with_native_certificate.{u} (fun _ =>
    True) fixed recenter (PreparedClassProviderWithNative.of_weak prepareClass) ε C1 C2 C1s C2s Cs
    τmin Cbirth Ctime Cgrad hε hstr analytic P g H IH pH recordsH hfixedH hrcH hcapH hcontrolH hwinH
    κH hκH hncH PK gK K IK pOld δOld ρOld B εOld κClass κOld qOld qsOld QbirthOld QzeroOld QallOld
    hQbirthOld pK recordsK hclassK hfixedOld hrcOld hcontrolK oldExtension.withTrue oldControl
    hZeroOld hQallOld c offset Aold hHhor hKB Bfuture R hBfuture hR
  obtain ⟨pNew, δNew, ρNew, εNew, κNewClass, κNew, qNew, qsNew, QzeroNew, QbirthNew, QallNew, r, κJ,
    nativeProjectionh1⟩ := nativeResult
  refine ⟨pNew, δNew, ρNew, εNew, κNewClass, κNew, qNew, qsNew, QzeroNew, QbirthNew, QallNew, r, κJ,
    ?_⟩
  have nativeProjectionfield2 := nativeProjectionh1.1
  have nativeProjectionh1Tail1 := nativeProjectionh1.2
  have nativeProjectionfield3 := nativeProjectionh1Tail1.1
  have nativeProjectionh1Tail2 := nativeProjectionh1Tail1.2
  have nativeProjectionfield4 := nativeProjectionh1Tail2.1
  have nativeProjectionh1Tail3 := nativeProjectionh1Tail2.2
  have nativeProjectionfield5 := nativeProjectionh1Tail3.1
  have nativeProjectionh1Tail4 := nativeProjectionh1Tail3.2
  have nativeProjectionfield6 := nativeProjectionh1Tail4.1
  have nativeProjectionh1Tail5 := nativeProjectionh1Tail4.2
  have nativeProjectionfield7 := nativeProjectionh1Tail5.1
  have nativeProjectionh1Tail6 := nativeProjectionh1Tail5.2
  have nativeProjectionfield8 := nativeProjectionh1Tail6.1
  have nativeProjectionh1Tail7 := nativeProjectionh1Tail6.2
  have nativeProjectionfield9 := nativeProjectionh1Tail7.1
  have nativeProjectionh1Tail8 := nativeProjectionh1Tail7.2
  have nativeProjectionfield10 := nativeProjectionh1Tail8.1
  have nativeProjectionh1Tail9 := nativeProjectionh1Tail8.2
  have nativeProjectionfield11 := nativeProjectionh1Tail9.1
  have nativeProjectionh1Tail10 := nativeProjectionh1Tail9.2
  have nativeProjectionfield12 := nativeProjectionh1Tail10.1
  have nativeProjectionh1Tail11 := nativeProjectionh1Tail10.2
  have nativeProjectionfield13 := nativeProjectionh1Tail11.1
  have nativeProjectionh1Tail12 := nativeProjectionh1Tail11.2
  have nativeProjectionfield14 := nativeProjectionh1Tail12.1
  have nativeProjectionh1Tail13 := nativeProjectionh1Tail12.2
  have nativeProjectionfield15 := nativeProjectionh1Tail13.1
  have nativeProjectionh1Tail14 := nativeProjectionh1Tail13.2
  have nativeProjectionfield16 := nativeProjectionh1Tail14.1
  have nativeProjectionh1Tail15 := nativeProjectionh1Tail14.2
  have nativeProjectionfield17 := nativeProjectionh1Tail15.1
  have nativeProjectionh1Tail16 := nativeProjectionh1Tail15.2
  have nativeProjectionfield18 := nativeProjectionh1Tail16.1
  have nativeProjectionh1Tail17 := nativeProjectionh1Tail16.2
  have nativeProjectionfield19 := nativeProjectionh1Tail17.1
  have nativeProjectionh1Tail18 := nativeProjectionh1Tail17.2
  have nativeProjectionfield20 := nativeProjectionh1Tail18.1
  have nativeProjectionh1Tail19 := nativeProjectionh1Tail18.2
  have nativeProjectionfield21 := nativeProjectionh1Tail19.1
  have nativeProjectionh1Tail20 := nativeProjectionh1Tail19.2
  have nativeProjectionfield22 := nativeProjectionh1Tail20.1
  have nativeProjectionh1Tail21 := nativeProjectionh1Tail20.2
  have nativeProjectionfield23 := nativeProjectionh1Tail21.1
  have nativeProjectionh1Tail22 := nativeProjectionh1Tail21.2
  have nativeProjectionh24 := nativeProjectionh1Tail22
  refine ⟨nativeProjectionfield2, nativeProjectionfield3, nativeProjectionfield4,
    nativeProjectionfield5, nativeProjectionfield6, nativeProjectionfield7, nativeProjectionfield8,
    nativeProjectionfield9, nativeProjectionfield10, nativeProjectionfield11,
    nativeProjectionfield12, nativeProjectionfield13, nativeProjectionfield14,
    nativeProjectionfield15, nativeProjectionfield16, nativeProjectionfield17,
    nativeProjectionfield18, nativeProjectionfield19, nativeProjectionfield20,
    nativeProjectionfield21, nativeProjectionfield22, nativeProjectionfield23, ?_⟩
  refine ⟨?_, ?_⟩
  · exact PreparedGeometricObservationExtensionWithNative.forget nativeProjectionh24.1
  · have nativeProjectionfield25 := nativeProjectionh24.2.1
    have nativeProjectionh26 := nativeProjectionh24.2.2
    refine ⟨nativeProjectionfield25, ?_⟩
    intro δcut ρcut εcut Dcut mcut nativeProjectionx27 nativeProjectionx28 nativeProjectionx29
      nativeProjectionx30
    have nativeProjectionh31 := @nativeProjectionh26 δcut ρcut εcut Dcut mcut nativeProjectionx27
      nativeProjectionx28 nativeProjectionx29 nativeProjectionx30
    obtain ⟨L, IL, pF, native, hwin, hrecK, hDK, hmK, haccK, hDH, hmH, haccH, hDNew, hmNew, haccNew,
      nativeProjectionh32⟩ := nativeProjectionh31
    refine ⟨L, IL, pF, native, hwin, hrecK, hDK, hmK, haccK, hDH, hmH, haccH, hDNew, hmNew, haccNew, ?_⟩
    dsimp only at nativeProjectionh32 ⊢
    obtain ⟨Kplus, IKplus, AK, IoldK, joinedK, J, IJ, AJ, IoldH, joinedH, hKhor, hJhor,
      nativeProjectionh33⟩ := nativeProjectionh32
    refine ⟨Kplus, IKplus, AK, IoldK, joinedK, J, IJ, AJ, IoldH, joinedH, hKhor, hJhor, ?_⟩
    have nativeProjectionfield34 := nativeProjectionh33.1
    have nativeProjectionh33Tail1 := nativeProjectionh33.2
    have nativeProjectionfield35 := nativeProjectionh33Tail1.1
    have nativeProjectionh33Tail2 := nativeProjectionh33Tail1.2
    have nativeProjectionfield36 := nativeProjectionh33Tail2.1
    have nativeProjectionh33Tail3 := nativeProjectionh33Tail2.2
    have nativeProjectionfield37 := nativeProjectionh33Tail3.1
    have nativeProjectionh33Tail4 := nativeProjectionh33Tail3.2
    have nativeProjectionfield38 := nativeProjectionh33Tail4.1
    have nativeProjectionh33Tail5 := nativeProjectionh33Tail4.2
    have nativeProjectionfield39 := nativeProjectionh33Tail5.1
    have nativeProjectionh33Tail6 := nativeProjectionh33Tail5.2
    have nativeProjectionh40 := nativeProjectionh33Tail6
    refine ⟨nativeProjectionfield34, nativeProjectionfield35, nativeProjectionfield36,
      nativeProjectionfield37, nativeProjectionfield38, nativeProjectionfield39, ?_⟩
    exact nativeProjectionh40.2

theorem exists_prepared_two_overlap_extension_with_closed_seam_with_distance_scalars
    (Cdist : ℝ≥0)
    (fixed : StaticCapScaffold) (recenter : ℝ)
    (prepareClass : PreparedDistanceClassProvider.{u} fixed recenter Cdist)
    (ε C1 C2 C1s C2s Cs τmin Cbirth : ℝ) (Ctime Cgrad : ℝ≥0) (hε : 0 < ε)
    (hstr : 1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 0 < τmin ∧ ε ≤ εStrong.{u})
    (analytic :
      ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ ε K.horizon →
        NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
    (pH : CutoffParameters)
    (recordsH : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH)
    (hfixedH : pH.fixed = fixed) (hrcH : pH.recenterConstant = recenter)
    (hcapH : StandardCap.transitionEnd < pH.modelRadius + 1)
    (hcontrolH : HistoryEventControl H)
    (hwinH : ∀ i b, ((recordsH i).static b).hasCanonicalWindow)
    (κH : ℝ) (hκH : 0 < κH) (hncH : H.NoncollapsedBefore κH ε H.horizon)
    (PK : OrientedThreeStage.{u}) (gK : PK.Metric)
    (K : RetainedCoreHistory.{u}) (IK : InitialIdentification PK gK K.toHistory)
    (pOld : CutoffParameters) (δOld ρOld B εOld κClass κOld qOld qsOld QbirthOld QzeroOld QallOld : ℝ)
    (hQbirthOld : max 1 (max qOld qsOld) ≤ QbirthOld)
    (pK : CutoffParameters)
    (recordsK : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pK)
    (hclassK : K.IsCanonicalCutoffRecordFamily pOld δOld ρOld recordsK)
    (hfixedOld : pOld.fixed = fixed) (hrcOld : pOld.recenterConstant = recenter)
    (hcontrolK : HistoryEventControl K)
    (oldExtension : PreparedGeometricObservationExtensionWithDistance Cdist PK gK B εOld κClass pOld δOld ρOld)
    (oldControl : ∀ (V : RetainedCoreHistory.{u})
      (_IV : InitialIdentification PK gK V.toHistory) (pV : CutoffParameters)
      (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
      V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily pOld δOld ρOld records →
      V.NoncollapsedBefore κOld ε V.horizon ∧
      NativeEstimates V ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
      ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
        (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
        V.toHistory.activeStage t ≠ 0 →
        ∀ y : (V.toHistory.stageAt t).Carrier,
          QbirthOld < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
          ∃ W : SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
            ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (hZeroOld : ∀ (V : ObservedHistory.{u}), InitialIdentification PK gK V →
      ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < QzeroOld)
    (hQallOld : QallOld = max QbirthOld QzeroOld)
    (c : ℝ) (offset : ℕ)
    (Aold : AffineEventPrefix K H c offset (Fin.last K.eventCount))
    (hHhor : H.horizon = K.horizon + c) (hKB : K.horizon < B)
    (Bfuture R : ℝ) (hBfuture : B < Bfuture) (hR : 0 < R) :
    ∃ (pNew : CutoffParameters)
      (δNew ρNew εNew κNewClass κNew qNew qsNew QzeroNew QbirthNew QallNew r κJ : ℝ),
      pNew.fixed = fixed ∧ pNew.recenterConstant = recenter ∧
      0 < δNew ∧ 0 < ρNew ∧ 0 < εNew ∧ εNew < 1 / 11 ∧
      0 < κNewClass ∧ 0 < κNew ∧ 0 < qNew ∧ qNew ≤ qsNew ∧ qsNew ≤ Cs * qNew ∧
      0 < QzeroNew ∧ max 1 (max qNew qsNew) ≤ QbirthNew ∧
      QallNew = max QbirthNew QzeroNew ∧ 0 < QallNew ∧
      0 < r ∧ r ≤ R ∧ QallNew ≤ (r ^ 2)⁻¹ ∧ 0 < κJ ∧
      StandardCap.transitionEnd < pNew.modelRadius + 1 ∧
      pNew.recenterConstant * δNew ≤ 1 / 2 ∧
      (∀ (V : ObservedHistory.{u}),
        InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V →
        ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < QzeroNew) ∧
      PreparedGeometricObservationExtensionWithDistance Cdist
        (K.stage (Fin.last K.eventCount)) (K.initialMetric (Fin.last K.eventCount))
        (Bfuture - K.time (Fin.last K.eventCount)) εNew κNewClass pNew δNew ρNew ∧
      (∀ (V : RetainedCoreHistory.{u})
        (_IV : InitialIdentification (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount)) V.toHistory)
        (pV : CutoffParameters)
        (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
        V.horizon ≤ Bfuture - K.time (Fin.last K.eventCount) →
        V.IsCanonicalCutoffRecordFamily pNew δNew ρNew records →
        V.NoncollapsedBefore κNew ε V.horizon ∧
        NativeEstimates V ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
          (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
          V.toHistory.activeStage t ≠ 0 →
          ∀ y : (V.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (L : RetainedCoreHistory.{u})
      (IL : InitialIdentification (K.stage (Fin.last K.eventCount))
        (K.initialMetric (Fin.last K.eventCount)) L.toHistory)
      (pF : CutoffParameters)
      (native : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pF)
      (hwin : ∀ i b, ((native i).static b).hasLinkedCanonicalWindow)
      (_hrecK : RecordHypFar (5 / 4) L native)
      (hDK : pK.modelRadius ≤ pF.modelRadius)
      (hmK : pK.modelOrder ≤ pF.modelOrder)
      (haccK : pF.modelAccuracy ≤ pK.modelAccuracy)
      (hDH : pH.modelRadius ≤ pF.modelRadius)
      (hmH : pH.modelOrder ≤ pF.modelOrder)
      (haccH : pF.modelAccuracy ≤ pH.modelAccuracy)
      (hDNew : pNew.modelRadius ≤ pF.modelRadius)
      (hmNew : pNew.modelOrder ≤ pF.modelOrder)
      (haccNew : pF.modelAccuracy ≤ pNew.modelAccuracy),
      let a := K.time (Fin.last K.eventCount)
      let b := H.time (Fin.last H.eventCount)
      let pCK := pF.withModelWindow pK.modelRadius pK.modelOrder pK.modelAccuracy
        pK.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccK)
      let coarseK := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pK.modelRadius_pos hDK hmK haccK
      let qK := pK.spliceAfter (translate_cutoff_parameters pCK a) K.horizon
      let pCH := pF.withModelWindow pH.modelRadius pH.modelOrder pH.modelAccuracy
        pH.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccH)
      let coarseH := fun i : Fin L.eventCount =>
        (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pH.modelRadius_pos hDH hmH haccH
      let qH := pH.spliceAfter (translate_cutoff_parameters pCH b) H.horizon
      let pReserve := pF.withModelWindow pNew.modelRadius pNew.modelOrder pNew.modelAccuracy
        pNew.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccNew)
      let reserved : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pReserve :=
        fun i => (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pNew.modelRadius_pos hDNew hmNew haccNew
      ∃ (Kplus : RetainedCoreHistory.{u}) (IKplus : InitialIdentification PK gK Kplus.toHistory)
        (AK : AffineEventPrefix L Kplus a K.eventCount (Fin.last L.eventCount))
        (IoldK : RawInitialPrefix K Kplus)
        (joinedK : ∀ i : Fin Kplus.eventCount, GeometricCutoffRecord Kplus.toHistory i qK)
        (J : RetainedCoreHistory.{u}) (IJ : InitialIdentification P g J.toHistory)
        (AJ : AffineEventPrefix L J b H.eventCount (Fin.last L.eventCount))
        (IoldH : RawInitialPrefix H J)
        (joinedH : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i qH)
        (hKhor : Kplus.horizon = L.horizon + a) (hJhor : J.horizon = L.horizon + b),
        (InitialIdentification.atZero (K.stage (Fin.last K.eventCount))
          (K.initialMetric (Fin.last K.eventCount))).IsPrefixOf IL ∧
        L.horizon = B - a ∧ Kplus.horizon = B ∧ J.horizon = B + c ∧
        IK.IsPrefixOf IKplus ∧ IH.IsPrefixOf IJ ∧
        (∀ i : Fin L.eventCount, (L.toHistory.event i).HasUniformDistanceScalar Cdist) ∧
        HistoryEventControl L ∧ HistoryEventControl Kplus ∧ HistoryEventControl J ∧
        L.IsCanonicalCutoffRecordFamily pNew δNew ρNew reserved ∧
        Kplus.IsCanonicalCutoffRecordFamily pOld δOld ρOld joinedK ∧
        L.NoncollapsedBefore κNew ε L.horizon ∧
        Kplus.NoncollapsedBefore κOld ε Kplus.horizon ∧
        J.NoncollapsedBefore κJ ε J.horizon ∧
        pF.fixed = fixed ∧ pF.recenterConstant = recenter ∧
        pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
        (∀ i : Fin L.eventCount,
          pF.delta (L.time i.succ) ≤ δcut ∧ pF.neckRadius (L.time i.succ) ≤ min r ρcut) ∧
        (∀ t : ℝ, HEq (Kplus.toHistory.stageMetric (Fin.last Kplus.eventCount) (t + a))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + b))
          (L.toHistory.stageMetric (Fin.last L.eventCount) t)) ∧
        (∀ t : ℝ, t ≤ K.horizon → qK.delta t = pK.delta t ∧
          qK.neckRadius t = pK.neckRadius t ∧ qK.protectedRadius t = pK.protectedRadius t) ∧
        (∀ t : ℝ, t ≤ H.horizon → qH.delta t = pH.delta t ∧
          qH.neckRadius t = pH.neckRadius t ∧ qH.protectedRadius t = pH.protectedRadius t) ∧
        (∀ i b, ((joinedH i).static b).hasCanonicalWindow) ∧
        (∀ i : Fin K.eventCount,
          HEq (joinedK (i.castLE IoldK.count_le)).nominalRadius (recordsK i).nominalRadius ∧
          HEq (joinedK (i.castLE IoldK.count_le)).delta (recordsK i).delta ∧
          HEq (joinedK (i.castLE IoldK.count_le)).order (recordsK i).order ∧
          HEq (joinedK (i.castLE IoldK.count_le)).neck (recordsK i).neck ∧
          HEq (joinedK (i.castLE IoldK.count_le)).static (recordsK i).static) ∧
        (∀ i : Fin H.eventCount,
          HEq (joinedH (i.castLE IoldH.count_le)).nominalRadius (recordsH i).nominalRadius ∧
          HEq (joinedH (i.castLE IoldH.count_le)).delta (recordsH i).delta ∧
          HEq (joinedH (i.castLE IoldH.count_le)).order (recordsH i).order ∧
          HEq (joinedH (i.castLE IoldH.count_le)).neck (recordsH i).neck ∧
          HEq (joinedH (i.castLE IoldH.count_le)).static (recordsH i).static) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedK (AK.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedK (AK.eventIndex i)).delta (native i).delta ∧
          HEq (joinedK (AK.eventIndex i)).order (native i).order ∧
          HEq (joinedK (AK.eventIndex i)).neck (native i).neck ∧
          HEq (joinedK (AK.eventIndex i)).static
            (fun b => translate_presented_static_cap (L.coreEvent i) a ((coarseK i).static b))) ∧
        (∀ i : Fin L.eventCount,
          HEq (joinedH (AJ.eventIndex i)).nominalRadius (native i).nominalRadius ∧
          HEq (joinedH (AJ.eventIndex i)).delta (native i).delta ∧
          HEq (joinedH (AJ.eventIndex i)).order (native i).order ∧
          HEq (joinedH (AJ.eventIndex i)).neck (native i).neck ∧
          HEq (joinedH (AJ.eventIndex i)).static
            (fun z => translate_presented_static_cap (L.coreEvent i) b ((coarseH i).static z))) ∧
        (∀ t : Icc (0 : ℝ) L.horizon,
          J.toHistory.stageAt (AJ.shiftTime hJhor t) =
            Kplus.toHistory.stageAt (AK.shiftTime hKhor t) ∧
          HEq (J.toHistory.stageMetric (J.toHistory.activeStage (AJ.shiftTime hJhor t))
              (AJ.shiftTime hJhor t))
            (Kplus.toHistory.stageMetric (Kplus.toHistory.activeStage (AK.shiftTime hKhor t))
              (AK.shiftTime hKhor t))) ∧
        NativeEstimates Kplus ε C1 C2 C1s C2s qOld qsOld τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) Kplus.toHistory.horizon,
          (t : ℝ) < Kplus.horizon →
          Kplus.time (Kplus.toHistory.activeStage t) = (t : ℝ) →
          Kplus.toHistory.activeStage t ≠ 0 →
          ∀ y : (Kplus.toHistory.stageAt t).Carrier,
            QbirthOld < metricScalarAt (Kplus.initialMetric (Kplus.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (Kplus.initialMetric (Kplus.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        NativeEstimates L ε C1 C2 C1s C2s qNew qsNew τmin Ctime Cgrad ∧
        (∀ t : Icc (0 : ℝ) L.toHistory.horizon,
          (t : ℝ) < L.horizon → L.time (L.toHistory.activeStage t) = (t : ℝ) →
          L.toHistory.activeStage t ≠ 0 →
          ∀ y : (L.toHistory.stageAt t).Carrier,
            QbirthNew < metricScalarAt (L.initialMetric (L.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (L.initialMetric (L.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε) ∧
        (∀ (T : Icc (0 : ℝ) J.horizon) (_hbuffer : (T : ℝ) < J.horizon)
          (t : Icc (0 : ℝ) (J.restrict T).horizon), b ≤ (t : ℝ) →
          ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
            QallOld < metricScalarAt
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) x →
            ∃ W : SpatialCanonicalWitness
              ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t)
                t) ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
              W.capTubeHasNeckChart ε) ∧
        ∃ (T : Icc (0 : ℝ) J.horizon)
          (hHT : H.horizon < (T : ℝ)) (_hbuffer : (T : ℝ) < J.horizon),
          (T : ℝ) = (H.horizon + J.horizon) / 2 ∧
          0 < (T : ℝ) - H.horizon ∧ 0 < J.horizon - (T : ℝ) ∧
          let O := J.restrict T
          let IO : InitialIdentification P g O.toHistory := IJ.restrict T
          IO.IsPrefixOf IJ ∧ O.horizon = (T : ℝ) ∧
          (∀ t : Icc (0 : ℝ) O.horizon,
            HEq (O.toHistory.stageMetric (O.toHistory.activeStage t) t)
              (J.toHistory.stageMetric
                (J.toHistory.activeStage
                  ⟨(t : ℝ), t.property.1, t.property.2.trans T.property.2⟩) t)) ∧
          let spatialAt : Icc (0 : ℝ) O.horizon → Prop := fun t =>
            ∀ x : (O.toHistory.stageAt t).Carrier,
              QallOld < metricScalarAt
                (O.toHistory.stageMetric (O.toHistory.activeStage t) t) x →
              ∃ W : SpatialCanonicalWitness
                (O.toHistory.stageMetric (O.toHistory.activeStage t) t)
                ε (max C1s Cbirth) (max C2s (max Cbirth (Cgrad : ℝ))) x,
                W.capTubeHasNeckChart ε
          let tSeam : Icc (0 : ℝ) O.horizon :=
            ⟨b, H.toHistory.time_nonneg _, H.time_le_horizon.trans hHT.le⟩
          let tOld : Icc (0 : ℝ) O.horizon := ⟨H.horizon, H.horizon_nonneg, hHT.le⟩
          spatialAt tSeam ∧ spatialAt tOld := by
  exact @exists_prepared_two_overlap_extension_with_closed_seam_with_native_certificate.{u} (fun K
    => ∀ i : Fin K.eventCount, (K.toHistory.event i).HasUniformDistanceScalar Cdist) fixed recenter
    prepareClass.toNative ε C1 C2 C1s C2s Cs τmin Cbirth Ctime Cgrad hε hstr analytic P g H IH pH
    recordsH hfixedH hrcH hcapH hcontrolH hwinH κH hκH hncH PK gK K IK pOld δOld ρOld B εOld κClass
    κOld qOld qsOld QbirthOld QzeroOld QallOld hQbirthOld pK recordsK hclassK hfixedOld hrcOld
    hcontrolK oldExtension.toNative oldControl hZeroOld hQallOld c offset Aold hHhor hKB Bfuture R
    hBfuture hR

end DifferentialGeometry.RicciFlow.Surgery
