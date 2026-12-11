module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DeepJoin
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RadialWindowTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar
public import DifferentialGeometry.Topology.MetricSpace.TruncatedDistanceLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTowerInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.DistanceData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.ReserveQualityData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.StepRetention
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Noncollapsing.PreparedOverlapExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordAccuracy
public import DifferentialGeometry.Analysis.Calculus.PrefixCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.GeneralPrefixExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.RadialWindowTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StrongStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongChainAffine
import all DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Noncollapsing.PreparedOverlapExtension
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordAccuracy
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry

public section

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial

open DifferentialGeometry.RicciFlow.LongTime.Noncollapsing (exists_prepared_two_overlap_extension_with_closed_seam_with_native_certificate_with_reserve_quality)
universe u

open DifferentialGeometry.RicciFlow.Surgery (overlapCastPoint)
open DifferentialGeometry.RicciFlow.Surgery (overlapCastPoint_heq)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (metricScalarAt_eq_of_heq)
open DifferentialGeometry.RicciFlow.Surgery (overlap_spatialWitness_transport)
open DifferentialGeometry.RicciFlow.Surgery (affine_future_neckRadius_budget)

section StrongChainJoin

open Set TopologicalSpace
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff

theorem s16d_incomingSlab_heq {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a e a' e' : ℝ} (ha : a = a')
    (he : e = e') (G : P.IncomingSlab a e) (G' : P.IncomingSlab a' e')
    (hm : ∀ t, G.flow.metric t = G'.flow.metric t) : HEq G G' := by
  subst ha he
  rcases G with ⟨lt, ⟨m⟩, eq, sm⟩
  rcases G' with ⟨lt', ⟨m'⟩, eq', sm'⟩
  obtain rfl : m = m' := funext hm
  rfl

theorem s16d_retainedEvent_heq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ} (ha : a = a')
    (hs : s = s') {E : RetainedCoreEvent P Q a s} {E' : RetainedCoreEvent P Q a' s'}
    (hd : E.discarded = E'.discarded) (hc : E.capped = E'.capped)
    (htr : HEq E.transition E'.transition) (hin : HEq E.incoming E'.incoming)
    (hterm : HEq E.terminal.metric E'.terminal.metric) (hout : E.outputMetric = E'.outputMetric)
    (hoo : HEq E.oldOutput E'.oldOutput) : HEq E E' := by
  subst ha hs
  rcases E with ⟨d, cp, tr, inc, ⟨tm, tconv⟩, out, oT, hoT, oO, hoO, hom, hev⟩
  rcases E' with ⟨d', cp', tr', inc', ⟨tm', tconv'⟩, out', oT', hoT', oO', hoO', hom', hev'⟩
  dsimp only at hd hc htr hin hterm hout hoo
  subst hd hc
  cases eq_of_heq htr
  cases eq_of_heq hin
  cases eq_of_heq hterm
  subst hout
  cases eq_of_heq hoo
  obtain rfl : oT = oT' := ContinuousMap.ext fun x => Subtype.ext ((hoT x).trans (hoT' x).symm)
  rfl

theorem s16d_translate_translate {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a₀ s₀ : ℝ}
    (E : RetainedCoreEvent P Q a₀ s₀) (a c : ℝ) :
    HEq (Surgery.translateRetainedCoreEvent (Surgery.translateRetainedCoreEvent E a) c)
      (Surgery.translateRetainedCoreEvent E (a + c)) := by
  refine s16d_retainedEvent_heq (add_assoc a₀ a c) (add_assoc s₀ a c) rfl rfl HEq.rfl
    (s16d_incomingSlab_heq (add_assoc a₀ a c) (add_assoc s₀ a c) _ _ fun t => ?_) ?_ rfl HEq.rfl
  · change E.incoming.flow.metric (t - c - a) = E.incoming.flow.metric (t - (a + c))
    congr 1
    ring
  · exact (eqRec_heq (φ := fun O : Opens P.Carrier => SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel O)
        (Surgery.translated_terminal_open (E.incoming.timeTranslate a) c).symm
        (Surgery.translateTerminalLimitMetric E.terminal a).metric).trans
      ((eqRec_heq (φ := fun O : Opens P.Carrier => SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel O)
          (Surgery.translated_terminal_open E.incoming a).symm E.terminal.metric).trans
        (eqRec_heq (φ := fun O : Opens P.Carrier => SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel O)
          (Surgery.translated_terminal_open E.incoming (a + c)).symm
          E.terminal.metric).symm)

theorem s16d_translate_congr {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : RetainedCoreEvent P Q a s} {E' : RetainedCoreEvent P' Q' a' s'} (hP : P' = P)
    (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E) (c : ℝ) :
    HEq (Surgery.translateRetainedCoreEvent E' c) (Surgery.translateRetainedCoreEvent E c) := by
  subst hP hQ ha hs
  cases eq_of_heq hE
  rfl

theorem s16d_rawPrefix_initial_heq {X Y : RetainedCoreHistory.{u}} (I : Surgery.RawInitialPrefix X Y)
    (i : Fin X.eventCount) :
    HEq (Y.initialMetric (i.castSucc.castLE (Nat.succ_le_succ I.count_le)))
      (X.initialMetric i.castSucc) := by
  have key : ∀ {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
      {E : RetainedCoreEvent P Q a s} {E' : RetainedCoreEvent P' Q' a' s'}, P' = P → Q' = Q →
      a' = a → s' = s → HEq E' E →
      HEq (E'.incoming.flow.metric a') (E.incoming.flow.metric a) := by
    intro P Q P' Q' a s a' s' E E' hP hQ ha hs hE
    subst hP hQ ha hs
    cases eq_of_heq hE
    rfl
  exact (heq_of_eq (Y.event_initial (i.castLE I.count_le))).symm.trans
    ((key (I.stage_eq i.castSucc) (I.stage_eq i.succ) (I.time_eq i.castSucc) (I.time_eq i.succ)
      (I.event_heq i)).trans (heq_of_eq (X.event_initial i)))

theorem affineEventPrefix_join {K H N Kp J : RetainedCoreHistory.{u}} {c a b : ℝ}
    {offset : ℕ} (AL : Surgery.AffineEventPrefix K H c offset (Fin.last K.eventCount))
    (IH : Surgery.RawInitialPrefix H J) (AJ : Surgery.AffineEventPrefix N J b H.eventCount (Fin.last N.eventCount))
    (IK : Surgery.RawInitialPrefix K Kp)
    (AK : Surgery.AffineEventPrefix N Kp a K.eventCount (Fin.last N.eventCount)) (hb : b = a + c) :
    Surgery.AffineEventPrefix Kp J c offset (Fin.last Kp.eventCount) := by
  subst hb
  have hH : H.eventCount = offset + K.eventCount := AL.count_eq
  have hJ : J.eventCount = H.eventCount + N.eventCount := AJ.count_eq
  have hKp : Kp.eventCount = K.eventCount + N.eventCount := AK.count_eq
  refine
    { count_eq := by change J.eventCount = offset + Kp.eventCount; omega
      time_eq := fun j => ?_
      stage_eq := fun j => ?_
      initialMetric_heq := fun j => ?_
      event_heq := fun j => ?_ }
  · have hj : j.val ≤ Kp.eventCount := Nat.le_of_lt_succ j.isLt
    by_cases hA : j.val ≤ K.eventCount
    · exact (IH.time_eq ⟨offset + j.val, by omega⟩).trans ((AL.time_eq ⟨j.val, by
        change j.val < K.eventCount + 1; omega⟩).trans
        (congrArg (· + c) (IK.time_eq ⟨j.val, by omega⟩).symm))
    · have e1 : (⟨offset + j.val, by omega⟩ : Fin (J.eventCount + 1)) =
          ⟨H.eventCount + (j.val - K.eventCount), by omega⟩ := Fin.ext (by
        change offset + j.val = H.eventCount + (j.val - K.eventCount); omega)
      have e2 : (j.castLE (Nat.succ_le_succ (Nat.le_of_eq rfl)) : Fin (Kp.eventCount + 1)) =
          ⟨K.eventCount + (j.val - K.eventCount), by omega⟩ := Fin.ext (by
        change j.val = K.eventCount + (j.val - K.eventCount); omega)
      have h1 := AJ.time_eq ⟨j.val - K.eventCount, by change _ < N.eventCount + 1; omega⟩
      have h2 := AK.time_eq ⟨j.val - K.eventCount, by change _ < N.eventCount + 1; omega⟩
      rw [congrArg J.time e1, congrArg Kp.time e2]
      change J.time ⟨H.eventCount + (j.val - K.eventCount), _⟩ =
        Kp.time ⟨K.eventCount + (j.val - K.eventCount), _⟩ + c
      rw [h1, h2]
      ring
  · have hj : j.val ≤ Kp.eventCount := Nat.le_of_lt_succ j.isLt
    by_cases hA : j.val ≤ K.eventCount
    · exact (IH.stage_eq ⟨offset + j.val, by omega⟩).trans ((AL.stage_eq ⟨j.val, by
        change j.val < K.eventCount + 1; omega⟩).trans (IK.stage_eq ⟨j.val, by omega⟩).symm)
    · have e1 : (⟨offset + j.val, by omega⟩ : Fin (J.eventCount + 1)) =
          ⟨H.eventCount + (j.val - K.eventCount), by omega⟩ := Fin.ext (by
        change offset + j.val = H.eventCount + (j.val - K.eventCount); omega)
      have e2 : (j.castLE (Nat.succ_le_succ (Nat.le_of_eq rfl)) : Fin (Kp.eventCount + 1)) =
          ⟨K.eventCount + (j.val - K.eventCount), by omega⟩ := Fin.ext (by
        change j.val = K.eventCount + (j.val - K.eventCount); omega)
      exact (congrArg J.stage e1).trans ((AJ.stage_eq ⟨j.val - K.eventCount, by
        change _ < N.eventCount + 1; omega⟩).trans ((AK.stage_eq ⟨j.val - K.eventCount, by
        change _ < N.eventCount + 1; omega⟩).symm.trans (congrArg Kp.stage e2).symm))
  · have hj : j.val ≤ Kp.eventCount := Nat.le_of_lt_succ j.isLt
    by_cases hA : j.val < K.eventCount
    · exact (s16d_rawPrefix_initial_heq IH ⟨offset + j.val, by omega⟩).trans
        ((AL.initialMetric_heq ⟨j.val, by change j.val < K.eventCount + 1; omega⟩).trans
          (s16d_rawPrefix_initial_heq IK ⟨j.val, hA⟩).symm)
    · have e1 : (⟨offset + j.val, by omega⟩ : Fin (J.eventCount + 1)) =
          ⟨H.eventCount + (j.val - K.eventCount), by omega⟩ := Fin.ext (by
        change offset + j.val = H.eventCount + (j.val - K.eventCount); omega)
      have e2 : (j.castLE (Nat.succ_le_succ (Nat.le_of_eq rfl)) : Fin (Kp.eventCount + 1)) =
          ⟨K.eventCount + (j.val - K.eventCount), by omega⟩ := Fin.ext (by
        change j.val = K.eventCount + (j.val - K.eventCount); omega)
      exact (congr_arg_heq J.initialMetric e1).trans
        ((AJ.initialMetric_heq ⟨j.val - K.eventCount, by change _ < N.eventCount + 1; omega⟩).trans
          ((AK.initialMetric_heq ⟨j.val - K.eventCount, by
            change _ < N.eventCount + 1; omega⟩).symm.trans
            (congr_arg_heq Kp.initialMetric e2).symm))
  · have hj : j.val < Kp.eventCount := j.isLt
    by_cases hA : j.val < K.eventCount
    · let i : Fin K.eventCount := ⟨j.val, hA⟩
      exact (IH.event_heq ⟨offset + j.val, by omega⟩).trans
        ((AL.event_heq i).trans (s16d_translate_congr (IK.stage_eq i.castSucc)
          (IK.stage_eq i.succ) (IK.time_eq i.castSucc) (IK.time_eq i.succ)
          (IK.event_heq i) c).symm)
    · let jN : Fin (Fin.last N.eventCount).val := ⟨j.val - K.eventCount, by
        change _ < N.eventCount; omega⟩
      have e1 : (⟨offset + j.val, by omega⟩ : Fin J.eventCount) =
          ⟨H.eventCount + jN.val, by omega⟩ := Fin.ext (by
        change offset + j.val = H.eventCount + (j.val - K.eventCount); omega)
      have e2 : (j.castLE (Nat.le_of_eq rfl) : Fin Kp.eventCount) =
          ⟨K.eventCount + jN.val, by omega⟩ := Fin.ext (by
        change j.val = K.eventCount + (j.val - K.eventCount); omega)
      have hK := s16d_translate_congr (AK.stage_eq jN.castSucc) (AK.stage_eq jN.succ)
        (AK.time_eq jN.castSucc) (AK.time_eq jN.succ) (AK.event_heq jN) c
      exact (congr_arg_heq J.coreEvent e1).trans ((AJ.event_heq jN).trans
        ((s16d_translate_translate (N.coreEvent (jN.castLE (Nat.le_of_eq rfl))) a c).symm.trans
          (hK.symm.trans (congr_arg_heq (fun i => Surgery.translateRetainedCoreEvent (Kp.coreEvent i) c)
            e2).symm)))

end StrongChainJoin

private theorem exists_prepared_spatial_step_with_quality_and_native_certificate_and_small_test_margin_with_reserve_quality
    (Dstar εReserve : ℝ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve)
    (certificate : RetainedCoreHistory.{u} → Prop)
    (joinCertificate :
      ∀ {H K J : RetainedCoreHistory.{u}} {c : ℝ},
        H.toHistory.IsPrefixOf J.toHistory →
        Surgery.AffineEventPrefix K J c H.eventCount (Fin.last K.eventCount) →
        certificate H → certificate K → certificate J)
    (pBase : CutoffParameters) (C : Surgery.ClosedBirthConstants)
    (cMax : ℝ) (hcMax : 0 < cMax)
    (prepareClass : Surgery.PreparedClassProviderWithNative certificate pBase.fixed pBase.recenterConstant)
    (analytic :
      ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ C.Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ C.epsilon K.horizon →
        Surgery.NativeEstimates K C.epsilon C.C1 C.C2 C.C1s C.C2s qcan qs C.tauMin C.Ctime C.Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              C.epsilon C.Cbirth (max C.Cbirth (C.Cgrad : ℝ)) y, W.capTubeHasNeckChart C.epsilon)
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {E B Bnext activation eta : ℝ}
    (L : PreparedSpatialState pBase C P g E B)
    (hFull : certificate L.history) (hNative : certificate L.native)
    (hExtension : Surgery.PreparedGeometricObservationExtensionWithNative certificate
      L.nativeStage L.nativeMetric (B - L.shift)
      L.prepared.epsilonClass L.prepared.kappaClass
      L.prepared.parameters L.prepared.deltaBound L.prepared.radiusBound)
    (hBBnext : B < Bnext)
    (hEactivation : E ≤ activation) (hactivationB : activation < B) (heta : 0 < eta) :
    let b := L.history.time (Fin.last L.history.eventCount)
    let Pnext := L.native.stage (Fin.last L.native.eventCount)
    let gnext := L.native.initialMetric (Fin.last L.native.eventCount)
    ∃ (nextClass : ClosedBirthPreparedClass pBase C Pnext gnext (Bnext - b)) (rNext : ℝ),
      nextClass.HasReserveQuality Dstar εReserve ∧
      Surgery.PreparedGeometricObservationExtensionWithNative certificate Pnext gnext (Bnext - b)
        nextClass.epsilonClass nextClass.kappaClass nextClass.parameters
        nextClass.deltaBound nextClass.radiusBound ∧
      0 < rNext ∧ rNext ≤ L.radius ∧ nextClass.Qall ≤ (rNext ^ 2)⁻¹ ∧
      rNext * Real.sqrt nextClass.Qall ≤ 100 * cMax ∧
      ∀ (εcut Dcut : ℝ) (mcut : ℕ), 0 < εcut → 0 < Dcut →
      (∀ d : ℝ, 0 < d → d < 1 → d ≤ L.parameters.delta E →
        ∃ R : PreparedSpatialState pBase C P g B Bnext,
          R.radius = rNext ∧ R.shift = b ∧ R.offset = L.history.eventCount ∧
          R.nativeStage = Pnext ∧ HEq R.nativeMetric gnext ∧
          HEq R.prepared nextClass ∧ (certificate R.history ∧ certificate R.native ∧
            Surgery.PreparedGeometricObservationExtensionWithNative certificate
              R.nativeStage R.nativeMetric (Bnext - R.shift)
              R.prepared.epsilonClass R.prepared.kappaClass
              R.prepared.parameters R.prepared.deltaBound R.prepared.radiusBound) ∧
          PreparedSpatialSuccessor L R activation eta d ∧
          Nonempty (PreparedSpatialStepRetention L R d eta εcut Dcut mcut)) ∧
      ∀ accuracyCap : ℝ, 0 < accuracyCap →
        ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d ≤ L.parameters.delta E ∧ d ≤ accuracyCap ∧
        ∃ R : PreparedSpatialState pBase C P g B Bnext,
          R.radius = rNext ∧ R.shift = b ∧ R.offset = L.history.eventCount ∧
          R.nativeStage = Pnext ∧ HEq R.nativeMetric gnext ∧
          HEq R.prepared nextClass ∧ (certificate R.history ∧ certificate R.native ∧
            Surgery.PreparedGeometricObservationExtensionWithNative certificate
              R.nativeStage R.nativeMetric (Bnext - R.shift)
              R.prepared.epsilonClass R.prepared.kappaClass
              R.prepared.parameters R.prepared.deltaBound R.prepared.radiusBound) ∧
          PreparedSpatialSuccessor L R activation eta d ∧
          Nonempty (PreparedSpatialStepRetention L R d eta εcut Dcut mcut) := by
  classical
  dsimp only
  let H := L.history
  let K := L.native
  let c := L.shift
  let a := K.time (Fin.last K.eventCount)
  let b := H.time (Fin.last H.eventCount)
  have hE : 0 ≤ E := L.horizon_eq ▸ H.horizon_nonneg
  have hEB : E < B := hEactivation.trans_lt hactivationB
  have hba : b = a + c := by
    have h := L.affine.stageIndex_time (Fin.last K.eventCount)
    rw [L.affine.stageIndex_last] at h
    exact h
  have hcapacity : (Bnext - c) - a = Bnext - b := by rw [hba]; ring
  have hcE : c ≤ E := by
    have h1 := L.horizon_affine
    have h2 := K.horizon_nonneg
    have h3 := L.horizon_eq
    change H.horizon = K.horizon + c at h1
    linarith only [h1, h2, h3]
  have hstr : 1 ≤ C.C1 ∧ 1 ≤ C.C2 ∧ 1 ≤ C.C1s ∧ 1 ≤ C.C2s ∧ 0 < C.tauMin ∧
      C.epsilon ≤ εStrong.{u} :=
    ⟨C.C1_ge_one, C.C2_ge_one, C.C1spatial_ge_one, C.C2spatial_ge_one, C.tauMin_pos,
      L.prepared.epsilon_strong⟩
  obtain ⟨pNew, δNew, ρNew, εNew, stepTail0⟩ :=
    exists_prepared_two_overlap_extension_with_closed_seam_with_native_certificate_with_reserve_quality
      Dstar εReserve hDstar hεReserve certificate pBase.fixed pBase.recenterConstant
      prepareClass C.epsilon C.C1 C.C2 C.C1s C.C2s C.Cs C.tauMin C.Cbirth
      C.Ctime C.Cgrad C.epsilon_pos hstr analytic
      P g H L.initial L.parameters L.records L.static_eq.1 L.static_eq.2.2.2.2
      L.modelRadius_bound L.eventControl L.windows L.kappa L.kappa_pos L.noncollapsed
      L.nativeStage L.nativeMetric K L.nativeInitial L.prepared.parameters
      L.prepared.deltaBound L.prepared.radiusBound (B - c) L.prepared.epsilonClass
      L.prepared.kappaClass L.prepared.kappa L.prepared.qcan L.prepared.qs
      L.prepared.Qbirth L.prepared.Qzero L.prepared.Qall L.prepared.Qbirth_ge
      L.nativeParameters L.nativeRecords L.nativeClass L.prepared.fixed_eq
      L.prepared.recenter_eq L.nativeEventControl hExtension L.prepared.control
      L.prepared.zero_bound L.prepared.Qall_eq c L.offset L.affine L.horizon_affine
      L.native_lt_capacity (Bnext - c) L.radius (sub_lt_sub_right hBBnext c) L.radius_pos
  obtain ⟨κNewClass, κNew, qNew, qsNew, stepTail1⟩ := stepTail0
  obtain ⟨QzeroNew, QbirthNew, QallNew, rSupply, stepTail2⟩ := stepTail1
  obtain ⟨κJ, hDReserve, hAccuracyReserve, hOrderReserve, stepTail3⟩ := stepTail2
  obtain ⟨hRadiusReserve, hStrongNew, hfixedNew, hrcNew, stepTail4⟩ := stepTail3
  obtain ⟨hδNew, hρNew, hεNew, hεNew11, stepTail5⟩ := stepTail4
  obtain ⟨hκNewClass, hκNew, hqNew, hqsNew, stepTail6⟩ := stepTail5
  obtain ⟨hqsNewC, hQzeroNew, hQbirthNew, hQallNew, stepTail7⟩ := stepTail6
  obtain ⟨hQallNewPos, hrSupply, hrSupplyOld, _hQallSupply, stepTail8⟩ := stepTail7
  obtain ⟨hκJ, hcapNew, hrecNew, zeroNew, stepTail9⟩ := stepTail8
  obtain ⟨newExtension, newControl, make⟩ := stepTail9
  obtain ⟨C1h, C2h, qh, hC1h, hC2h, hC1hb, hC2hb, hqh, hStrongV⟩ := hStrongNew
  let nextClass : ClosedBirthPreparedClass pBase C (K.stage (Fin.last K.eventCount))
      (K.initialMetric (Fin.last K.eventCount)) (Bnext - b) := {
    parameters := pNew
    deltaBound := δNew
    radiusBound := ρNew
    epsilonClass := εNew
    kappaClass := κNewClass
    kappa := κNew
    qcan := qNew
    qs := qsNew
    Qzero := QzeroNew
    Qbirth := QbirthNew
    Qall := QallNew
    fixed_eq := hfixedNew
    recenter_eq := hrcNew
    deltaBound_pos := hδNew
    radiusBound_pos := hρNew
    epsilonClass_pos := hεNew
    epsilonClass_small := hεNew11
    kappaClass_pos := hκNewClass
    kappa_pos := hκNew
    qcan_pos := hqNew
    qcan_le_qs := hqsNew
    qs_le := hqsNewC
    Qzero_pos := hQzeroNew
    Qbirth_ge := hQbirthNew
    Qall_eq := hQallNew
    Qall_pos := hQallNewPos
    modelRadius_bound := hcapNew
    recenter_bound := hrecNew
    zero_bound := zeroNew
    extension := by
      rw [← hcapacity]
      exact newExtension.forget
    control := by
      intro V IV pV records hVB hclass
      exact newControl V IV pV records (hVB.trans_eq hcapacity.symm) hclass
    epsilon_strong := L.prepared.epsilon_strong
    eventSlabRadiusCoefficient := C1h
    eventSlabScalarComparison := C2h
    qStrong := qh
    eventSlabRadiusCoefficient_ge_one := hC1h
    eventSlabScalarComparison_ge_one := hC2h
    eventSlabRadiusCoefficient_le := hC1hb
    eventSlabScalarComparison_le := hC2hb
    qs_le_qStrong := hqh
    strongControl := by
      intro V IV pV records hVB hclass
      exact hStrongV V IV pV records (hVB.trans_eq hcapacity.symm) hclass }
  have hReserve : nextClass.HasReserveQuality Dstar εReserve :=
    ⟨hDReserve, hAccuracyReserve, hOrderReserve, hRadiusReserve⟩
  have hNextExtension : Surgery.PreparedGeometricObservationExtensionWithNative certificate
      (K.stage (Fin.last K.eventCount)) (K.initialMetric (Fin.last K.eventCount)) (Bnext - b)
      nextClass.epsilonClass nextClass.kappaClass nextClass.parameters
      nextClass.deltaBound nextClass.radiusBound := by
    dsimp only [nextClass]
    rw [← hcapacity]
    exact newExtension
  have hsqrt : 0 < Real.sqrt nextClass.Qall := Real.sqrt_pos.2 nextClass.Qall_pos
  obtain ⟨rNext, hrNext, hrNextR, hqrNext⟩ := DifferentialGeometry.Analysis.Calculus.exists_pos_le_and_le_inv_sq
    (R := min rSupply (100 * cMax / Real.sqrt nextClass.Qall))
    (lt_min hrSupply (div_pos (mul_pos (by norm_num) hcMax) hsqrt))
    (lt_max_of_lt_left nextClass.Qall_pos : 0 < max nextClass.Qall nextClass.qStrong)
  have hrSupplyBound : rNext ≤ rSupply := hrNextR.trans (min_le_left _ _)
  have hrNextOld : rNext ≤ L.radius := hrSupplyBound.trans hrSupplyOld
  have hQallr : nextClass.Qall ≤ (rNext ^ 2)⁻¹ := (le_max_left _ _).trans hqrNext
  have hqStrongr : nextClass.qStrong ≤ (rNext ^ 2)⁻¹ := (le_max_right _ _).trans hqrNext
  have hFit : rNext * Real.sqrt nextClass.Qall ≤ 100 * cMax :=
    (le_div_iff₀ hsqrt).mp (hrNextR.trans (min_le_right _ _))
  refine ⟨nextClass, rNext, hReserve, hNextExtension, hrNext, hrNextOld, hQallr, hFit, ?_⟩
  intro εcut Dcut mcut hεcut hDcut
  have makeState : ∀ d : ℝ, 0 < d → d < 1 → d ≤ L.parameters.delta E →
      ∃ R : PreparedSpatialState pBase C P g B Bnext,
        R.radius = rNext ∧ R.shift = b ∧ R.offset = H.eventCount ∧
        R.nativeStage = K.stage (Fin.last K.eventCount) ∧
        HEq R.nativeMetric (K.initialMetric (Fin.last K.eventCount)) ∧
        HEq R.prepared nextClass ∧ (certificate R.history ∧ certificate R.native ∧
          Surgery.PreparedGeometricObservationExtensionWithNative certificate
            R.nativeStage R.nativeMetric (Bnext - R.shift)
            R.prepared.epsilonClass R.prepared.kappaClass
            R.prepared.parameters R.prepared.deltaBound R.prepared.radiusBound) ∧
        PreparedSpatialSuccessor L R activation eta d ∧
        Nonempty (PreparedSpatialStepRetention L R d eta εcut Dcut mcut) := by
    as_aux_lemma =>
      intro d hd hdone hdOld
      obtain ⟨N, IN, pF, native, makeTail0⟩ :=
        make d (min rNext (eta * rNext)) εcut Dcut mcut
          hd (lt_min hrNext (mul_pos heta hrNext)) hεcut hDcut
      obtain ⟨hwin, hrecK, hDK, hmK, makeTail1⟩ := makeTail0
      obtain ⟨haccK, hDH, hmH, haccH, makeTail2⟩ := makeTail1
      obtain ⟨hDNew, hmNew, haccNew, Kplus, makeTail3⟩ := makeTail2
      obtain ⟨IKplus, AK, IoldK, joinedK, makeTail4⟩ := makeTail3
      obtain ⟨J, IJ, AJ, IoldH, makeTail5⟩ := makeTail4
      obtain ⟨joinedH, hKhor, hJhor, hIN, makeTail6⟩ := makeTail5
      obtain ⟨hNB, hKplusB, hJB, hIKplus, makeTail7⟩ := makeTail6
      obtain ⟨hIJ, hCertificateN, hcontrolN, hcontrolKplus, makeTail8⟩ := makeTail7
      obtain ⟨hcontrolJ, hclassNew, hclassKplus, hncN, makeTail9⟩ := makeTail8
      obtain ⟨hncKplus, hncJ, hfixedFine, hrcFine, makeTail10⟩ := makeTail9
      obtain ⟨haccFine, hradFine, horderFine, hfineSupply, makeTail11⟩ := makeTail10
      obtain ⟨hfinalKplus, hfinalJ, hpastK, hpastH, makeTail12⟩ := makeTail11
      obtain ⟨hwinJ, hOldK, hOldH, hTailK, makeTail13⟩ := makeTail12
      obtain ⟨hTailH, hsame, hestKplus, hbirthKplus, makeTail14⟩ := makeTail13
      obtain ⟨hestN, hbirthN, closed, _⟩ := makeTail14
      have hfine : ∀ i : Fin N.eventCount,
          pF.delta (N.time i.succ) ≤ d ∧
            pF.neckRadius (N.time i.succ) ≤ min rNext (eta * rNext) := by
        intro i
        exact ⟨(hfineSupply i).1, (hfineSupply i).2.trans (min_le_right _ _)⟩
      have hJoinedCertificates : certificate Kplus ∧ certificate J :=
        ⟨joinCertificate hIKplus.1 AK hNative hCertificateN,
          joinCertificate hIJ.1 AJ hFull hCertificateN⟩
      have hJB' : J.horizon = B := by simpa only [sub_add_cancel] using hJB
      have hNB' : N.horizon = B - b := by
        have h := hNB
        change N.horizon = (B - c) - a at h
        rw [h, hba]
        ring
      let pCH := pF.withModelWindow L.parameters.modelRadius L.parameters.modelOrder
        L.parameters.modelAccuracy L.parameters.modelRadius_pos
        (pF.modelAccuracy_pos.trans_le haccH)
      let q0 := L.parameters.spliceAfter (Surgery.translateCutoffParameters pCH b) H.horizon
      let qDelta := q0.spliceAfter { q0 with
        delta := fun _ => d,
        delta_pos := fun _ _ => hd, delta_lt_one := fun _ _ => hdone } H.horizon
      have hdeltaFine : ∀ i : Fin N.eventCount, pCH.delta (N.time i.succ) ≤ d :=
        fun i => (hfine i).1
      have hradiusFine : ∀ i : Fin N.eventCount,
          pCH.neckRadius (N.time i.succ) ≤ rNext :=
        fun i => (hfine i).2.trans (min_le_left _ _)
      have hradiusEta : ∀ i : Fin N.eventCount,
          pCH.neckRadius (N.time i.succ) ≤ eta * rNext :=
        fun i => (hfine i).2.trans (min_le_right _ _)
      obtain ⟨hdeltaAnti, hDeltaNeck, hDeltaProtected, hDeltaPast, hDeltaAfter, accuracyRecords⟩ :=
        Surgery.exists_prescribed_accuracy_records_at_join (H := H) AJ L.parameters pCH hd hdone
          (fun _ hs _ ht hst => L.delta_antitone hs.1 ht.1 hst)
          (by
            have h : H.horizon = E := L.horizon_eq
            rw [h]
            exact hdOld) hdeltaFine
      have hlinkCoarseH : ∀ i b, (((native i).restrictModelWindow
          (fun b => (hwin i b).hasCanonicalWindow) L.parameters.modelRadius_pos hDH hmH
            haccH).static b).hasLinkedCanonicalWindow :=
        fun i b => GeometricCutoffRecord.hasLinkedCanonicalWindow_restrictModelWindow
          (native i) (fun b => (hwin i b).hasCanonicalWindow) (hwin i)
          L.parameters.modelRadius_pos hDH hmH haccH L.modelRadius_bound b
      have hlinkJoined : ∀ j b, ((joinedH j).static b).hasLinkedCanonicalWindow :=
        Surgery.joined_static_linked (pH := L.parameters) (pC := pCH) (q := q0) IoldH AJ
          ⟨rfl, rfl, rfl, rfl⟩
          ⟨L.static_eq.1.trans hfixedFine.symm, rfl, rfl, rfl⟩ L.records
          (fun i => (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            L.parameters.modelRadius_pos hDH hmH haccH)
          joinedH (fun i => (hOldH i).2.2.2.2) (fun i => (hTailH i).2.2.2.2) L.linked
          hlinkCoarseH
      have hradJoined : RadialWindows J joinedH :=
        joined_static_radial (pH := L.parameters) (pC := pCH) (q := q0) IoldH AJ
          ⟨rfl, rfl, rfl, rfl⟩
          ⟨L.static_eq.1.trans hfixedFine.symm, rfl, rfl, rfl⟩ L.records
          (fun i => (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            L.parameters.modelRadius_pos hDH hmH haccH)
          joinedH (fun i => (hOldH i).2.2.2.2) (fun i => (hTailH i).2.2.2.2) L.radial
          (radialWindows_restrictModelWindow native (fun i b => (hwin i b).hasCanonicalWindow)
            L.parameters.modelRadius_pos hDH hmH haccH hrecK.2)
      obtain ⟨recordsDelta, hrecordsDelta, hwindowsDelta⟩ := accuracyRecords joinedH hwinJ
      have hradDelta : RadialWindows J recordsDelta :=
        fun i => Surgery.radial_of_record_static_heq (joinedH i) (recordsDelta i) rfl rfl rfl rfl
          (hrecordsDelta i).2.2.2.2.2 (hradJoined i)
      have hlinkDelta : ∀ i b, ((recordsDelta i).static b).hasLinkedCanonicalWindow :=
        fun i => linked_of_record_static_heq (joinedH i) (recordsDelta i) rfl rfl rfl rfl
          (hrecordsDelta i).2.2.2.2.2 (hlinkJoined i)
      let pFinal := ({ qDelta with
        neckRadius := L.parameters.neckRadius,
        neckRadius_pos := L.parameters.neckRadius_pos }).spliceAfter
        { qDelta with
          neckRadius := fun _ => rNext,
          neckRadius_pos := fun _ _ => hrNext } activation
      obtain ⟨hradiusAnti, hFinalDelta, hFinalProtected, hFinalFixed, hFinalModelRadius,
        hFinalModelOrder, hFinalModelAccuracy, hFinalRecenter,
        hRadiusBefore, hRadiusAfter, hFinalPast, hRadiusBudget, radiusRecords⟩ :=
        Surgery.exists_delayed_canonical_radius_records_at_join (H := H) AJ L.parameters pCH qDelta hDeltaNeck
          hrNext hrNextOld L.radius_antitone
          (fun t ht => L.radius_after t (L.horizon_eq.symm.trans_le ht))
          (L.horizon_eq.trans_le hEactivation) hradiusFine
      obtain ⟨recordsFinal, hrecordsFinal, hwindowsFinal⟩ :=
        radiusRecords recordsDelta hwindowsDelta
      have hlinkedFinal : ∀ i b, ((recordsFinal i).static b).hasLinkedCanonicalWindow :=
        fun i => linked_of_record_static_heq (recordsDelta i) (recordsFinal i)
          hFinalFixed hFinalModelRadius hFinalModelOrder hFinalModelAccuracy
          (hrecordsFinal i).2.2.2.2.2 (hlinkDelta i)
      have hradFinal : RadialWindows J recordsFinal :=
        fun i => Surgery.radial_of_record_static_heq (recordsDelta i) (recordsFinal i)
          hFinalFixed hFinalModelRadius hFinalModelOrder hFinalModelAccuracy
          (hrecordsFinal i).2.2.2.2.2 (hradDelta i)
      have hPast : ∀ t : ℝ, t ≤ E →
          pFinal.delta t = L.parameters.delta t ∧
          pFinal.neckRadius t = L.parameters.neckRadius t ∧
          pFinal.protectedRadius t = L.parameters.protectedRadius t := by
        intro t ht
        have htH : t ≤ H.horizon := ht.trans_eq L.horizon_eq.symm
        exact ⟨(hFinalPast t htH).1.trans (hDeltaPast t htH).1,
          (hFinalPast t htH).2.1.trans (hDeltaPast t htH).2.1,
          (hFinalPast t htH).2.2.trans (hDeltaPast t htH).2.2⟩
      have hDeltaFinal : ∀ t : ℝ, E < t → pFinal.delta t = d := by
        intro t ht
        exact (congrFun hFinalDelta t).trans
          (hDeltaAfter t (L.horizon_eq.trans_lt ht))
      have hRadiusBound : ∀ t : ℝ, E ≤ t → pFinal.neckRadius t ≤ L.radius := by
        intro t ht
        have h := hradiusAnti hE (hE.trans ht) ht
        rw [(hPast E le_rfl).2.1, L.radius_after E le_rfl] at h
        exact h
      have hcanonical : ∀ t : Icc (0 : ℝ) J.toHistory.horizon, (t : ℝ) < B →
          ∀ x : (J.toHistory.stageAt t).Carrier,
            (pFinal.neckRadius t ^ 2)⁻¹ < metricScalarAt
              (J.toHistory.stageMetric (J.toHistory.activeStage t) t) x →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
              (J.toHistory.stageMetric (J.toHistory.activeStage t) t)
              C.epsilon (max C.C1s C.Cbirth) (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) x,
              W.capTubeHasNeckChart C.epsilon := by
        as_aux_lemma =>
          intro t htB x hx
          by_cases htE : (t : ℝ) < E
          · let tOld : Icc (0 : ℝ) H.horizon :=
              ⟨(t : ℝ), t.property.1, htE.le.trans_eq L.horizon_eq.symm⟩
            have hstage : H.toHistory.stageAt tOld = J.toHistory.stageAt t :=
              hIJ.1.stageAt_eq tOld
            have hmetric :
                HEq (H.toHistory.stageMetric (H.toHistory.activeStage tOld) tOld)
                  (J.toHistory.stageMetric (J.toHistory.activeStage t) t) :=
              hIJ.1.sliceMetric_heq tOld
            let xOld := overlapCastPoint hstage.symm x
            have hpoint : HEq xOld x := overlapCastPoint_heq hstage.symm x
            have hscalar := metricScalarAt_eq_of_heq hstage hmetric hpoint
            rw [(hPast (t : ℝ) htE.le).2.1, ← hscalar] at hx
            obtain ⟨W, hW⟩ := L.canonical tOld htE xOld hx
            obtain ⟨W', hW', _⟩ := overlap_spatialWitness_transport hstage hmetric hpoint W hW
            exact ⟨W', hW'⟩
          · have hEt : E ≤ (t : ℝ) := le_of_not_gt htE
            have hmaxB : max E (t : ℝ) < B := max_lt hEB htB
            have hmaxT : max E (t : ℝ) < (max E (t : ℝ) + B) / 2 := by
              linarith only [hmaxB]
            let T : Icc (0 : ℝ) J.horizon :=
              ⟨(max E (t : ℝ) + B) / 2, by
                have hnonneg := hE.trans (le_max_left E (t : ℝ))
                linarith only [hnonneg, hmaxB], by rw [hJB']; linarith only [hmaxB]⟩
            have hbuffer : (T : ℝ) < J.horizon := by
              change (max E (t : ℝ) + B) / 2 < J.horizon
              rw [hJB']
              linarith only [hmaxB]
            have htT : (t : ℝ) ≤ (T : ℝ) := (le_max_right E (t : ℝ)).trans hmaxT.le
            let tO : Icc (0 : ℝ) (J.restrict T).horizon := ⟨(t : ℝ), t.property.1, htT⟩
            have hstage : (J.restrict T).toHistory.stageAt tO = J.toHistory.stageAt t :=
              J.toHistory.restrict_stageAt T tO
            have hmetric :
                HEq ((J.restrict T).toHistory.stageMetric
                  ((J.restrict T).toHistory.activeStage tO) tO)
                  (J.toHistory.stageMetric (J.toHistory.activeStage t) t) :=
              J.toHistory.restrict_sliceMetric T tO
            let xO := overlapCastPoint hstage.symm x
            have hpoint : HEq xO x := overlapCastPoint_heq hstage.symm x
            have hscalar := metricScalarAt_eq_of_heq hstage hmetric hpoint
            have hradiusPos := pFinal.neckRadius_pos (t : ℝ) t.property.1
            have hthreshold : L.prepared.Qall ≤ (pFinal.neckRadius t ^ 2)⁻¹ :=
              L.threshold_le.trans (inv_anti₀ (sq_pos_of_pos hradiusPos)
                (pow_le_pow_left₀ hradiusPos.le (hRadiusBound (t : ℝ) hEt) 2))
            have hxO : L.prepared.Qall < metricScalarAt
                ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage tO) tO)
                xO := by
              rw [hscalar]
              exact hthreshold.trans_lt hx
            obtain ⟨W, hW⟩ := closed T hbuffer tO
              (H.time_le_horizon.trans (L.horizon_eq.trans_le hEt)) xO hxO
            obtain ⟨W', hW', _⟩ := overlap_spatialWitness_transport hstage hmetric hpoint W hW
            exact ⟨W', hW'⟩
      have hRecent : ∀ i : Fin J.eventCount, E < J.time i.succ →
          ∀ h, (recordsFinal i).nominalRadius h ≤ eta * rNext := by
        as_aux_lemma =>
          intro i hi h
          have htime := J.toHistory.time_nonneg i.succ
          have hdeltaPos := q0.delta_pos (J.time i.succ) htime
          have hdeltaOne := q0.delta_lt_one (J.time i.succ) htime
          have hdeltaSq : q0.delta (J.time i.succ) ^ 2 ≤ 1 := by
            simpa only [one_pow] using pow_le_pow_left₀ hdeltaPos.le hdeltaOne.le 2
          have hsmall := (joinedH i).nominal_small h
          have hproduct : q0.delta (J.time i.succ) ^ 2 * q0.neckRadius (J.time i.succ) ≤
              q0.neckRadius (J.time i.succ) :=
            mul_le_of_le_one_left (q0.neckRadius_pos _ htime).le hdeltaSq
          have hfuture := affine_future_neckRadius_budget (H := H) AJ L.parameters pCH hradiusEta
            i (L.horizon_eq.trans_lt hi)
          calc
            (recordsFinal i).nominalRadius h = (joinedH i).nominalRadius h :=
              congrFun ((hrecordsFinal i).1.trans (hrecordsDelta i).1) h
            _ ≤ q0.neckRadius (J.time i.succ) := hsmall.le.trans hproduct
            _ ≤ eta * rNext := hfuture
      let pReserve := pF.withModelWindow pNew.modelRadius pNew.modelOrder pNew.modelAccuracy
        pNew.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccNew)
      let reserved : ∀ i : Fin N.eventCount, GeometricCutoffRecord N.toHistory i pReserve :=
        fun i => (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
            pNew.modelRadius_pos hDNew hmNew haccNew
      have hrecKplus : RecordHypFar (5 / 4) Kplus joinedK := by
        as_aux_lemma =>
          refine ⟨?_, ?_⟩
          · exact deepNecks_join AK (L.native.toHistory.time_nonneg _) IoldK IoldK.count_le
              L.nativeRecords native joinedK
              (fun i => ⟨(hOldK i).1, (hOldK i).2.1, (hOldK i).2.2.1, (hOldK i).2.2.2.1⟩)
              (fun i => ⟨(hTailK i).1, (hTailK i).2.1, (hTailK i).2.2.1, (hTailK i).2.2.2.1⟩)
              (fun i => L.nativeRecordHyp.1 i) (fun i => hrecK.1 i)
          · let pCK5 := pF.withModelWindow L.nativeParameters.modelRadius
              L.nativeParameters.modelOrder L.nativeParameters.modelAccuracy
              L.nativeParameters.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccK)
            exact DifferentialGeometry.RicciFlow.LongTime.joined_static_radial (pH := L.nativeParameters) (pC := pCK5)
              (q := L.nativeParameters.spliceAfter
                (Surgery.translateCutoffParameters pCK5 (K.time (Fin.last K.eventCount))) K.horizon)
              IoldK AK ⟨rfl, rfl, rfl, rfl⟩
              ⟨L.nativeClass.1.trans (L.prepared.fixed_eq.trans hfixedFine.symm), rfl, rfl, rfl⟩
              L.nativeRecords
              (fun i => (native i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
                L.nativeParameters.modelRadius_pos hDK hmK haccK)
              joinedK (fun i => (hOldK i).2.2.2.2) (fun i => (hTailK i).2.2.2.2)
              L.nativeRecordHyp.2
              (radialWindows_restrictModelWindow native (fun i b => (hwin i b).hasCanonicalWindow)
                L.nativeParameters.modelRadius_pos hDK hmK haccK hrecK.2)
      have hKstr := L.prepared.strongControl Kplus IKplus _ joinedK hKplusB.le hclassKplus
        hrecKplus
      have hJhorK : J.horizon = Kplus.horizon + c := by
        rw [hJhor, hKhor]
        change N.horizon + b = N.horizon + a + c
        rw [hba]
        ring
      have hstrong := step_strong (H := H) (J := J) (Kp := Kplus) (c := c) (E := E) (B := B)
        (r := L.radius) (qS := L.prepared.qStrong) (ε := C.epsilon) (C1 := L.spatialRadiusCoefficient) (C2 := L.spatialScalarComparison)
        (C1c := L.prepared.eventSlabRadiusCoefficient) (C2c := L.prepared.eventSlabScalarComparison)
        (C1' := max L.spatialRadiusCoefficient L.prepared.eventSlabRadiusCoefficient) (C2' := max L.spatialScalarComparison L.prepared.eventSlabScalarComparison)
        L.parameters.neckRadius pFinal.neckRadius L.horizon_eq hJB' hIJ.1
        (affineEventPrefix_join L.affine IoldH AJ IoldK AK hba) hJhorK
        (Surgery.finalMetric_join hba hfinalJ hfinalKplus) hcE (fun t ht => (hPast t ht).2.1)
        (fun t ht => pFinal.neckRadius_pos t ht) hRadiusBound L.strong_threshold_le
        (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)
        (fun t ht hreg x hx => L.strong t ht hreg x hx) hKstr.1 hKstr.2
      let R : PreparedSpatialState pBase C P g B Bnext := {
        history := J
        initial := IJ
        horizon_eq := hJB'
        parameters := pFinal
        records := recordsFinal
        static_eq := L.static_eq
        modelRadius_bound := L.modelRadius_bound
        eventControl := hcontrolJ
        windows := hwindowsFinal
        linked := hlinkedFinal
        radial := hradFinal
        kappa := κJ
        kappa_pos := hκJ
        noncollapsed := hncJ
        nativeStage := K.stage (Fin.last K.eventCount)
        nativeMetric := K.initialMetric (Fin.last K.eventCount)
        native := N
        nativeInitial := IN
        nativeParameters := pReserve
        nativeRecords := reserved
        shift := b
        offset := H.eventCount
        prepared := nextClass
        nativeClass := hclassNew
        nativeRecordHyp := ⟨fun i => hrecK.1 i,
          radialWindows_restrictModelWindow native (fun i b => (hwin i b).hasCanonicalWindow)
            pNew.modelRadius_pos hDNew hmNew haccNew hrecK.2⟩
        nativeEventControl := hcontrolN
        affine := AJ
        horizon_affine := hJhor
        native_lt_capacity := by rw [hNB']; exact sub_lt_sub_right hBBnext b
        finalMetric_heq := hfinalJ
        radius := rNext
        radius_pos := hrNext
        threshold_le := hQallr
        radius_antitone := hradiusAnti
        radius_after := fun t ht => hRadiusAfter t (hactivationB.trans_le ht)
        delta_antitone := by
          intro s hs t ht hst
          rw [congrFun hFinalDelta t, congrFun hFinalDelta s]
          exact hdeltaAnti hs ht hst
        canonical := hcanonical
        spatialRadiusCoefficient := max L.spatialRadiusCoefficient L.prepared.eventSlabRadiusCoefficient
        spatialScalarComparison := max L.spatialScalarComparison L.prepared.eventSlabScalarComparison
        spatialRadiusCoefficient_ge_one := le_max_of_le_left L.spatialRadiusCoefficient_ge_one
        spatialScalarComparison_ge_one := le_max_of_le_left L.spatialScalarComparison_ge_one
        spatialRadiusCoefficient_le := max_le L.spatialRadiusCoefficient_le L.prepared.eventSlabRadiusCoefficient_le
        spatialScalarComparison_le := max_le L.spatialScalarComparison_le L.prepared.eventSlabScalarComparison_le
        strong_threshold_le := hqStrongr
        strong := hstrong }
      have hSuccessor : PreparedSpatialSuccessor L R activation eta d := by
        as_aux_lemma =>
          refine {
            initial_prefix := hIJ
            count_le := IoldH.count_le
            parameters_past := hPast
            records_preserved := ?_
            radius_le := hrNextOld
            radius_before_activation := hRadiusBefore
            radius_after_activation := hRadiusAfter
            delta_after := hDeltaFinal
            recent_records := hRecent }
          intro i
          have hd := hrecordsDelta (i.castLE IoldH.count_le)
          have hr := hrecordsFinal (i.castLE IoldH.count_le)
          have ho := hOldH i
          exact ⟨(heq_of_eq (hr.1.trans hd.1)).trans ho.1,
            (heq_of_eq (hr.2.1.trans hd.2.1)).trans ho.2.1,
            (heq_of_eq (hr.2.2.1.trans hd.2.2.1)).trans ho.2.2.1,
            (hr.2.2.2.1.trans hd.2.2.2.1).trans ho.2.2.2.1,
            (hr.2.2.2.2.2.trans hd.2.2.2.2.2).trans ho.2.2.2.2⟩
      refine ⟨R, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl,
        ⟨hJoinedCertificates.2, hCertificateN, hNextExtension⟩, hSuccessor, ?_⟩
      refine ⟨{
        fineParameters := pF
        fineRecords := native
        fineWindows := fun i b => (hwin i b).hasCanonicalWindow
        fineLinked := hwin
        fine_fixed := hfixedFine
        fine_recenter := hrcFine
        fine_accuracy := haccFine
        fine_radius := hradFine
        fine_order := horderFine
        fine_cutoff := hfine
        full_radius := hDH
        full_order := hmH
        full_accuracy := haccH
        reserve_radius := hDNew
        reserve_order := hmNew
        reserve_accuracy := haccNew
        native_parameters := rfl
        native_records := fun _ => HEq.rfl
        full_records := ?_
        oldNative := Kplus
        oldNativeInitial := IKplus
        oldNativeParameters := L.nativeParameters.spliceAfter
          (Surgery.translateCutoffParameters
            (pF.withModelWindow L.nativeParameters.modelRadius
              L.nativeParameters.modelOrder L.nativeParameters.modelAccuracy
              L.nativeParameters.modelRadius_pos (pF.modelAccuracy_pos.trans_le haccK)) a)
          K.horizon
        oldNativeRecords := joinedK
        oldNativeAffine := AK
        oldNativeRawPrefix := IoldK
        oldNativeInitial_prefix := hIKplus
        oldNative_horizon := hKplusB
        oldNative_horizon_affine := hKhor
        oldNative_class := hclassKplus
        oldNative_finalMetric := hfinalKplus
        oldNative_records_preserved := hOldK
        oldNative_estimates := hestKplus }⟩
      intro i
      have hd := hrecordsDelta (AJ.eventIndex i)
      have hr := hrecordsFinal (AJ.eventIndex i)
      have ht := hTailH i
      exact ⟨(heq_of_eq (hr.1.trans hd.1)).trans ht.1,
        (heq_of_eq (hr.2.1.trans hd.2.1)).trans ht.2.1,
        (heq_of_eq (hr.2.2.1.trans hd.2.2.1)).trans ht.2.2.1,
        (hr.2.2.2.1.trans hd.2.2.2.1).trans ht.2.2.2.1,
        (hr.2.2.2.2.2.trans hd.2.2.2.2.2).trans ht.2.2.2.2⟩
  refine ⟨makeState, ?_⟩
  intro accuracyCap haccuracyCap
  let d : ℝ := min (1 / 2) (min (L.parameters.delta E) accuracyCap)
  have hd : 0 < d :=
    lt_min (by norm_num) (lt_min (L.parameters.delta_pos E hE) haccuracyCap)
  have hdone : d < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hdOld : d ≤ L.parameters.delta E := (min_le_right _ _).trans (min_le_left _ _)
  have hdCap : d ≤ accuracyCap := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨d, hd, hdone, hdOld, hdCap, makeState d hd hdone hdOld⟩

theorem exists_prepared_spatial_step_with_quality_and_distance_scalars_and_small_test_margin_with_reserve_quality
    (Dstar εReserve : ℝ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve)
    (Cdist : ℝ≥0)
    (pBase : CutoffParameters) (C : Surgery.ClosedBirthConstants)
    (cMax : ℝ) (hcMax : 0 < cMax)
    (prepareClass : Surgery.PreparedDistanceClassProvider.{u} pBase.fixed pBase.recenterConstant Cdist)
    (analytic :
      ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ C.Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ C.epsilon K.horizon →
        Surgery.NativeEstimates K C.epsilon C.C1 C.C2 C.C1s C.C2s qcan qs C.tauMin C.Ctime C.Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              C.epsilon C.Cbirth (max C.Cbirth (C.Cgrad : ℝ)) y, W.capTubeHasNeckChart C.epsilon)
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {E B Bnext activation eta : ℝ}
    (L : PreparedSpatialState pBase C P g E B)
    (hL : L.DistanceData Cdist)
    (hBBnext : B < Bnext)
    (hEactivation : E ≤ activation) (hactivationB : activation < B) (heta : 0 < eta) :
    let b := L.history.time (Fin.last L.history.eventCount)
    let Pnext := L.native.stage (Fin.last L.native.eventCount)
    let gnext := L.native.initialMetric (Fin.last L.native.eventCount)
    ∃ (nextClass : ClosedBirthPreparedClass pBase C Pnext gnext (Bnext - b)) (rNext : ℝ),
      nextClass.HasReserveQuality Dstar εReserve ∧
      nextClass.HasDistanceExtension Cdist ∧
      0 < rNext ∧ rNext ≤ L.radius ∧ nextClass.Qall ≤ (rNext ^ 2)⁻¹ ∧
      rNext * Real.sqrt nextClass.Qall ≤ 100 * cMax ∧
      ∀ (εcut Dcut : ℝ) (mcut : ℕ), 0 < εcut → 0 < Dcut →
      (∀ d : ℝ, 0 < d → d < 1 → d ≤ L.parameters.delta E →
        ∃ R : PreparedSpatialState pBase C P g B Bnext,
          R.radius = rNext ∧ R.shift = b ∧ R.offset = L.history.eventCount ∧
          R.nativeStage = Pnext ∧ HEq R.nativeMetric gnext ∧
          HEq R.prepared nextClass ∧ R.DistanceData Cdist ∧
          PreparedSpatialSuccessor L R activation eta d ∧
          Nonempty (PreparedSpatialStepRetention L R d eta εcut Dcut mcut)) ∧
      ∀ accuracyCap : ℝ, 0 < accuracyCap →
        ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d ≤ L.parameters.delta E ∧ d ≤ accuracyCap ∧
        ∃ R : PreparedSpatialState pBase C P g B Bnext,
          R.radius = rNext ∧ R.shift = b ∧ R.offset = L.history.eventCount ∧
          R.nativeStage = Pnext ∧ HEq R.nativeMetric gnext ∧
          HEq R.prepared nextClass ∧ R.DistanceData Cdist ∧
          PreparedSpatialSuccessor L R activation eta d ∧
          Nonempty (PreparedSpatialStepRetention L R d eta εcut Dcut mcut) := by
  obtain ⟨nextClass, rNext, hReserve, hExtension, hrNext, hrOld, hThreshold, hFit, make⟩ :=
    exists_prepared_spatial_step_with_quality_and_native_certificate_and_small_test_margin_with_reserve_quality
      Dstar εReserve hDstar hεReserve (fun K => ∀ i : Fin K.eventCount,
        (K.toHistory.event i).HasUniformDistanceScalar Cdist)
      (by
        intro H K J c hp A hH hK
        exact Surgery.hasUniformDistanceScalar_at_affine_join hp A hH hK)
      pBase C cMax hcMax prepareClass.toNative analytic L hL.full hL.native hL.extension
      hBBnext hEactivation hactivationB heta
  refine ⟨nextClass, rNext, hReserve, hExtension, hrNext, hrOld, hThreshold, hFit, ?_⟩
  intro εcut Dcut mcut hεcut hDcut
  obtain ⟨makeExact, makeCap⟩ := make εcut Dcut mcut hεcut hDcut
  refine ⟨?_, ?_⟩
  · intro d hd hdOne hdOld
    obtain ⟨R, hRadius, hShift, hOffset, hStage, hMetric, hClass, hCert, hSucc, hRetain⟩ :=
      makeExact d hd hdOne hdOld
    exact ⟨R, hRadius, hShift, hOffset, hStage, hMetric, hClass,
      ⟨hCert.1, hCert.2.1, hCert.2.2⟩, hSucc, hRetain⟩
  · intro accuracyCap hCap
    obtain ⟨d, hd, hdOne, hdOld, hdCap, R,
      hRadius, hShift, hOffset, hStage, hMetric, hClass, hCert, hSucc, hRetain⟩ :=
      makeCap accuracyCap hCap
    exact ⟨d, hd, hdOne, hdOld, hdCap, R,
      hRadius, hShift, hOffset, hStage, hMetric, hClass,
      ⟨hCert.1, hCert.2.1, hCert.2.2⟩, hSucc, hRetain⟩

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
