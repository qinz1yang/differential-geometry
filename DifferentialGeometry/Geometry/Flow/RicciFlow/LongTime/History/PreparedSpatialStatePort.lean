module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStatePort

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

structure ClosedBirthPreparedClass (pBase : CutoffParameters) (C : ClosedBirthConstants)
    (P : OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ) where
  parameters : CutoffParameters
  (deltaBound radiusBound epsilonClass kappaClass kappa qcan qs Qzero Qbirth Qall : ℝ)
  fixed_eq : parameters.fixed = pBase.fixed
  recenter_eq : parameters.recenterConstant = pBase.recenterConstant
  deltaBound_pos : 0 < deltaBound
  radiusBound_pos : 0 < radiusBound
  epsilonClass_pos : 0 < epsilonClass
  epsilonClass_small : epsilonClass < 1 / 11
  kappaClass_pos : 0 < kappaClass
  kappa_pos : 0 < kappa
  qcan_pos : 0 < qcan
  qcan_le_qs : qcan ≤ qs
  qs_le : qs ≤ C.Cs * qcan
  Qzero_pos : 0 < Qzero
  Qbirth_ge : max 1 (max qcan qs) ≤ Qbirth
  Qall_eq : Qall = max Qbirth Qzero
  Qall_pos : 0 < Qall
  modelRadius_bound : StandardCap.transitionEnd < parameters.modelRadius + 1
  recenter_bound : parameters.recenterConstant * deltaBound ≤ 1 / 2
  zero_bound : ∀ (V : ObservedHistory.{u}), InitialIdentification P g V →
    ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < Qzero
  extension : PreparedGeometricObservationExtension P g B epsilonClass kappaClass
    parameters deltaBound radiusBound
  control : ∀ (V : RetainedCoreHistory.{u}) (_IV : InitialIdentification P g V.toHistory)
    (pV : CutoffParameters)
    (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
    V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily parameters deltaBound radiusBound records →
    V.NoncollapsedBefore kappa C.epsilon V.horizon ∧
    NativeEstimates V C.epsilon C.C1 C.C2 C.C1s C.C2s qcan qs C.tauMin C.Ctime C.Cgrad ∧
    ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
      (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
      V.toHistory.activeStage t ≠ 0 →
      ∀ y : (V.toHistory.stageAt t).Carrier,
        Qbirth < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
        ∃ W : Geometry.Neck.SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
          C.epsilon C.Cbirth (max C.Cbirth (C.Cgrad : ℝ)) y,
          W.capTubeHasNeckChart C.epsilon
  epsilon_strong : C.epsilon ≤ εStrong.{u}
  (eventSlabRadiusCoefficient eventSlabScalarComparison qStrong : ℝ)
  eventSlabRadiusCoefficient_ge_one : 1 ≤ eventSlabRadiusCoefficient
  eventSlabScalarComparison_ge_one : 1 ≤ eventSlabScalarComparison
  eventSlabRadiusCoefficient_le : eventSlabRadiusCoefficient ≤ strongC1.{u} C.epsilon C.C1
  eventSlabScalarComparison_le : eventSlabScalarComparison ≤ strongC2.{u} C.epsilon C.C2 C.Cgrad
  qs_le_qStrong : qs ≤ qStrong
  strongControl : ∀ (V : RetainedCoreHistory.{u}) (_IV : InitialIdentification P g V.toHistory)
    (pV : CutoffParameters)
    (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
    V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily parameters deltaBound radiusBound records →
    RecordHypFar (5 / 4) V records →
    V.EventSlabsStronglyCanonicalFull C.epsilon C.epsilon eventSlabRadiusCoefficient eventSlabScalarComparison qStrong
      (Fin.last V.eventCount) ∧
    ∀ hfinal : V.time (Fin.last V.eventCount) < V.horizon,
      V.StronglyCanonicalBeforeFull (Fin.last V.eventCount)
        ((V.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl)
        C.epsilon C.epsilon eventSlabRadiusCoefficient eventSlabScalarComparison qStrong V.horizon

structure PreparedSpatialState (pBase : CutoffParameters) (C : ClosedBirthConstants)
    (P : OrientedThreeStage.{u}) (g : P.Metric) (E B : ℝ) where
  history : RetainedCoreHistory.{u}
  initial : InitialIdentification P g history.toHistory
  horizon_eq : history.horizon = E
  parameters : CutoffParameters
  records : ∀ i : Fin history.eventCount,
    GeometricCutoffRecord history.toHistory i parameters
  static_eq : parameters.fixed = pBase.fixed ∧ parameters.modelRadius = pBase.modelRadius ∧
    parameters.modelOrder = pBase.modelOrder ∧ parameters.modelAccuracy = pBase.modelAccuracy ∧
    parameters.recenterConstant = pBase.recenterConstant
  modelRadius_bound : StandardCap.transitionEnd < parameters.modelRadius + 1
  eventControl : HistoryEventControl history
  windows : ∀ i b, ((records i).static b).hasCanonicalWindow
  linked : ∀ i b, ((records i).static b).hasLinkedCanonicalWindow
  radial : RadialWindows history records
  kappa : ℝ
  kappa_pos : 0 < kappa
  noncollapsed : history.NoncollapsedBefore kappa C.epsilon history.horizon
  nativeStage : OrientedThreeStage.{u}
  nativeMetric : nativeStage.Metric
  native : RetainedCoreHistory.{u}
  nativeInitial : InitialIdentification nativeStage nativeMetric native.toHistory
  nativeParameters : CutoffParameters
  nativeRecords : ∀ i : Fin native.eventCount,
    GeometricCutoffRecord native.toHistory i nativeParameters
  shift : ℝ
  offset : ℕ
  prepared : ClosedBirthPreparedClass pBase C nativeStage nativeMetric (B - shift)
  nativeClass : native.IsCanonicalCutoffRecordFamily prepared.parameters
    prepared.deltaBound prepared.radiusBound nativeRecords
  nativeRecordHyp : RecordHypFar (5 / 4) native nativeRecords
  nativeEventControl : HistoryEventControl native
  affine : AffineEventPrefix native history shift offset (Fin.last native.eventCount)
  horizon_affine : history.horizon = native.horizon + shift
  native_lt_capacity : native.horizon < B - shift
  finalMetric_heq : ∀ t : ℝ,
    HEq (history.toHistory.stageMetric (Fin.last history.eventCount) (t + shift))
      (native.toHistory.stageMetric (Fin.last native.eventCount) t)
  radius : ℝ
  radius_pos : 0 < radius
  threshold_le : prepared.Qall ≤ (radius ^ 2)⁻¹
  radius_antitone : AntitoneOn parameters.neckRadius (Ici 0)
  radius_after : ∀ t : ℝ, E ≤ t → parameters.neckRadius t = radius
  delta_antitone : AntitoneOn parameters.delta (Ici 0)
  canonical : ∀ t : Icc (0 : ℝ) history.toHistory.horizon, (t : ℝ) < E →
    ∀ x : (history.toHistory.stageAt t).Carrier,
      (parameters.neckRadius t ^ 2)⁻¹ < metricScalarAt
        (history.toHistory.stageMetric (history.toHistory.activeStage t) t) x →
      ∃ W : Geometry.Neck.SpatialCanonicalWitness
        (history.toHistory.stageMetric (history.toHistory.activeStage t) t)
        C.epsilon (max C.C1s C.Cbirth) (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) x,
        W.capTubeHasNeckChart C.epsilon
  (spatialRadiusCoefficient spatialScalarComparison : ℝ)
  spatialRadiusCoefficient_ge_one : 1 ≤ spatialRadiusCoefficient
  spatialScalarComparison_ge_one : 1 ≤ spatialScalarComparison
  spatialRadiusCoefficient_le : spatialRadiusCoefficient ≤ strongC1.{u} C.epsilon C.C1
  spatialScalarComparison_le : spatialScalarComparison ≤ strongC2.{u} C.epsilon C.C2 C.Cgrad
  strong_threshold_le : prepared.qStrong ≤ (radius ^ 2)⁻¹
  strong : ∀ t : Icc (0 : ℝ) history.toHistory.horizon, (t : ℝ) < E →
    history.time (history.toHistory.activeStage t) < (t : ℝ) →
    ∀ x : (history.toHistory.stageAt t).Carrier,
      (parameters.neckRadius t ^ 2)⁻¹ < metricScalarAt
        (history.toHistory.stageMetric (history.toHistory.activeStage t) t) x →
      ∃ W : Geometry.Neck.SpatialCanonicalWitness
          (history.toHistory.stageMetric (history.toHistory.activeStage t) t)
          C.epsilon spatialRadiusCoefficient spatialScalarComparison x,
        W.capTubeHasNeckChart C.epsilon ∧
        ∀ nk, W.alternative = Geometry.Neck.SpatialCanonicalAlternative.neck nk →
          ∃ (s' : ℝ) (G : (history.stage (history.toHistory.activeStage t)).IncomingSlab
              (history.time (history.toHistory.activeStage t)) s'),
            (∀ τ ∈ Icc (history.time (history.toHistory.activeStage t)) (t : ℝ),
              G.flow.base.metric τ = history.toHistory.stageMetric
                (history.toHistory.activeStage t) τ) ∧
            history.toHistory.HistoryStrongNeckFull (history.toHistory.activeStage t) G
              C.epsilon x t

structure PreparedSpatialSuccessor {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {E B Bnext : ℝ}
    (L : PreparedSpatialState pBase C P g E B)
    (R : PreparedSpatialState pBase C P g B Bnext) (activation eta d : ℝ) : Prop where
  initial_prefix : L.initial.IsPrefixOf R.initial
  count_le : L.history.eventCount ≤ R.history.eventCount
  parameters_past : ∀ t : ℝ, t ≤ E →
    R.parameters.delta t = L.parameters.delta t ∧
    R.parameters.neckRadius t = L.parameters.neckRadius t ∧
    R.parameters.protectedRadius t = L.parameters.protectedRadius t
  records_preserved : ∀ i : Fin L.history.eventCount,
    HEq (R.records (i.castLE count_le)).nominalRadius (L.records i).nominalRadius ∧
    HEq (R.records (i.castLE count_le)).delta (L.records i).delta ∧
    HEq (R.records (i.castLE count_le)).order (L.records i).order ∧
    HEq (R.records (i.castLE count_le)).neck (L.records i).neck ∧
    HEq (R.records (i.castLE count_le)).static (L.records i).static
  radius_le : R.radius ≤ L.radius
  radius_before_activation : ∀ t : ℝ, t ≤ activation →
    R.parameters.neckRadius t = L.parameters.neckRadius t
  radius_after_activation : ∀ t : ℝ, activation < t →
    R.parameters.neckRadius t = R.radius
  delta_after : ∀ t : ℝ, E < t → R.parameters.delta t = d
  recent_records : ∀ i : Fin R.history.eventCount, E < R.history.time i.succ →
    ∀ h, (R.records i).nominalRadius h ≤ eta * R.radius

end DifferentialGeometry.RicciFlow.Surgery
