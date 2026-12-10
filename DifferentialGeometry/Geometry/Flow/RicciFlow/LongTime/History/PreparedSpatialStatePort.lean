module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedDistanceDataPort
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
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialScalarUpperBound

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.History
universe u

structure ClosedBirthPreparedClass (pBase : CutoffParameters) (C : Surgery.ClosedBirthConstants)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ) where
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
  modelRadius_bound : DifferentialGeometry.Geometry.Neck.transitionEnd < parameters.modelRadius + 1
  recenter_bound : parameters.recenterConstant * deltaBound ≤ 1 / 2
  zero_bound : ∀ (V : EventData.ObservedHistory.{u}), InitialIdentification P g V →
    ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < Qzero
  extension : Surgery.PreparedGeometricObservationExtension P g B epsilonClass kappaClass
    parameters deltaBound radiusBound
  control : ∀ (V : RetainedCoreHistory.{u}) (_IV : InitialIdentification P g V.toHistory)
    (pV : CutoffParameters)
    (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
    V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily parameters deltaBound radiusBound records →
    V.NoncollapsedBefore kappa C.epsilon V.horizon ∧
    Surgery.NativeEstimates V C.epsilon C.C1 C.C2 C.C1s C.C2s qcan qs C.tauMin C.Ctime C.Cgrad ∧
    ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
      (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
      V.toHistory.activeStage t ≠ 0 →
      ∀ y : (V.toHistory.stageAt t).Carrier,
        Qbirth < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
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

structure PreparedSpatialState (pBase : CutoffParameters) (C : Surgery.ClosedBirthConstants)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (E B : ℝ) where
  history : RetainedCoreHistory.{u}
  initial : InitialIdentification P g history.toHistory
  horizon_eq : history.horizon = E
  parameters : CutoffParameters
  records : ∀ i : Fin history.eventCount,
    GeometricCutoffRecord history.toHistory i parameters
  static_eq : parameters.fixed = pBase.fixed ∧ parameters.modelRadius = pBase.modelRadius ∧
    parameters.modelOrder = pBase.modelOrder ∧ parameters.modelAccuracy = pBase.modelAccuracy ∧
    parameters.recenterConstant = pBase.recenterConstant
  modelRadius_bound : DifferentialGeometry.Geometry.Neck.transitionEnd < parameters.modelRadius + 1
  eventControl : Surgery.HistoryEventControl history
  windows : ∀ i b, ((records i).static b).hasCanonicalWindow
  linked : ∀ i b, ((records i).static b).hasLinkedCanonicalWindow
  radial : RadialWindows history records
  kappa : ℝ
  kappa_pos : 0 < kappa
  noncollapsed : history.NoncollapsedBefore kappa C.epsilon history.horizon
  nativeStage : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}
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
  nativeEventControl : Surgery.HistoryEventControl native
  affine : Surgery.AffineEventPrefix native history shift offset (Fin.last native.eventCount)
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
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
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
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          (history.toHistory.stageMetric (history.toHistory.activeStage t) t)
          C.epsilon spatialRadiusCoefficient spatialScalarComparison x,
        W.capTubeHasNeckChart C.epsilon ∧
        ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
          ∃ (s' : ℝ) (G : (history.stage (history.toHistory.activeStage t)).IncomingSlab
              (history.time (history.toHistory.activeStage t)) s'),
            (∀ τ ∈ Icc (history.time (history.toHistory.activeStage t)) (t : ℝ),
              G.flow.metric τ = history.toHistory.stageMetric
                (history.toHistory.activeStage t) τ) ∧
            history.toHistory.HistoryStrongNeckFull (history.toHistory.activeStage t) G
              C.epsilon x t

structure PreparedSpatialSuccessor {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {E B Bnext : ℝ}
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

end DifferentialGeometry.RicciFlow.LongTime.History
set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.History
universe u

theorem exists_prepared_class_native_order
    (Dstar εReserve : ℝ) (mmod : ℕ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve)
    (certificate : RetainedCoreHistory.{u} → Prop)
    (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ)
    (prepareClass : Surgery.PreparedClassProviderWithNative certificate fixed recenter)
    (ε C1 C2 C1s C2s Cs τmin Cbirth : ℝ) (Ctime Cgrad : ℝ≥0) (hε : 0 < ε)
    (hstr : 1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 0 < τmin ∧ ε ≤ εStrong.{u})
    (analytic :
      ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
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
        Surgery.NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ Qzero : ℝ, 0 < Qzero ∧
      (∀ (V : EventData.ObservedHistory.{u}), InitialIdentification P g V →
        ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < Qzero) ∧
    ∀ B : ℝ, 0 < B →
    ∃ (p₀ : CutoffParameters) (δb ρb εClass κClass κ qcan qs Qbirth Qall : ℝ),
      Dstar ≤ p₀.modelRadius ∧ p₀.modelAccuracy ≤ εReserve ∧
      2 ≤ p₀.modelOrder ∧ mmod ≤ p₀.modelOrder ∧ 32 * Qall * ρb ^ 2 ≤ 1 ∧
      (∃ C1h C2h qh : ℝ, 1 ≤ C1h ∧ 1 ≤ C2h ∧ C1h ≤ strongC1.{u} ε C1 ∧
        C2h ≤ strongC2.{u} ε C2 Cgrad ∧ qs ≤ qh ∧
        ∀ (V : RetainedCoreHistory.{u}) (_IV : InitialIdentification P g V.toHistory)
          (pV : CutoffParameters)
          (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
          V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily p₀ δb ρb records →
          RecordHypFar (5 / 4) V records →
          V.EventSlabsStronglyCanonicalFull ε ε C1h C2h qh (Fin.last V.eventCount) ∧
          ∀ hfinal : V.time (Fin.last V.eventCount) < V.horizon,
            V.StronglyCanonicalBeforeFull (Fin.last V.eventCount)
              ((V.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl) ε ε C1h C2h qh
              V.horizon) ∧
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ 0 < ρb ∧ 0 < εClass ∧ εClass < 1 / 11 ∧ 0 < κClass ∧ 0 < κ ∧
      0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
      max 1 (max qcan qs) ≤ Qbirth ∧ Qall = max Qbirth Qzero ∧ 0 < Qall ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      Surgery.PreparedGeometricObservationExtensionWithNative certificate P g B εClass κClass p₀ δb ρb ∧
      ∀ (V : RetainedCoreHistory.{u}) (_IV : InitialIdentification P g V.toHistory)
        (pV : CutoffParameters)
        (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
        V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily p₀ δb ρb records →
        V.NoncollapsedBefore κ ε V.horizon ∧
        Surgery.NativeEstimates V ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
          (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
          V.toHistory.activeStage t ≠ 0 →
          ∀ y : (V.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε := by
  obtain ⟨Qzero, hQzero, zeroBound⟩ := exists_scalar_lt_at_initial_metric P g
  refine ⟨Qzero, hQzero, zeroBound, ?_⟩
  intro B hB
  obtain ⟨εClass, κClass, hεClass, hεClass11, hκClass, prepare⟩ := prepareClass P g B hB
  obtain ⟨κ, hκ, enlarge⟩ :=
    Surgery.History.exists_noncollapsedBefore_radius_enlargement hκClass hεClass hε
  obtain ⟨qcan, qs, Qbirth, δAnal, ρAnal, εAnal, DAnal, mAnal,
    hqcan, hqs, hqsC, hQbirth, hδAnal, hρAnal, hεAnal, _hDAnal, control⟩ :=
    analytic P g B κ hB hκ
  have hU := native_strongFull_uniform_radial_spec.{u} hε hstr.2.2.2.2.2
  obtain ⟨qh, δS, ρS, εS, DS, mS, hqh, hδS, hρS, hεS, hDS, hX⟩ :=
    hU P g B hB C1 C2 C1s C2s qcan qs τmin Ctime Cgrad κ hstr.1 hstr.2.1 hstr.2.2.1
      hstr.2.2.2.1 hqcan hqs hstr.2.2.2.2.1 hκ
  have hQallPos : 0 < max Qbirth Qzero := hQzero.trans_le (le_max_right _ _)
  have hRoot : 0 < Real.sqrt (64 * max Qbirth Qzero) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) hQallPos)
  obtain ⟨p₀, δb, ρb, hfixed, hrc, hδb, hδAnalBound, hρb, hρRequest,
    haccRequest, hradRequest, hordRequest, hcap, hrec, classNC, extension⟩ :=
    prepare (min δAnal δS) (min (min ρAnal ρS) (Real.sqrt (64 * max Qbirth Qzero))⁻¹)
      (min (min εAnal εS) εReserve) (max (max DAnal DS) Dstar) (max (max mAnal mS) (max 2 mmod))
      (lt_min hδAnal hδS) (lt_min (lt_min hρAnal hρS) (inv_pos.mpr hRoot))
      (lt_min (lt_min hεAnal hεS) hεReserve) (hDstar.trans_le (le_max_right _ _))
  have hδAnalB : δb ≤ δAnal := hδAnalBound.trans (min_le_left _ _)
  have hδSB : δb ≤ δS := hδAnalBound.trans (min_le_right _ _)
  have hρAnalBound : ρb ≤ ρAnal :=
    hρRequest.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρSB : ρb ≤ ρS := hρRequest.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρRoot : ρb ≤ (Real.sqrt (64 * max Qbirth Qzero))⁻¹ :=
    hρRequest.trans (min_le_right _ _)
  have hacc : p₀.modelAccuracy ≤ εAnal :=
    haccRequest.trans ((min_le_left _ _).trans (min_le_left _ _))
  have haccS : p₀.modelAccuracy ≤ εS :=
    haccRequest.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrad : DAnal ≤ p₀.modelRadius :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hradRequest
  have hradS : DS ≤ p₀.modelRadius :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hradRequest
  have hord : mAnal ≤ p₀.modelOrder :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hordRequest
  have hordS : mS ≤ p₀.modelOrder :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hordRequest
  have hReserveRadius : Dstar ≤ p₀.modelRadius := (le_max_right _ _).trans hradRequest
  have hReserveAccuracy : p₀.modelAccuracy ≤ εReserve :=
    haccRequest.trans (min_le_right _ _)
  have hReserveOrder : 2 ≤ p₀.modelOrder :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hordRequest
  have hReqOrder : mmod ≤ p₀.modelOrder :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hordRequest
  have hReserveScale : 32 * max Qbirth Qzero * ρb ^ 2 ≤ 1 := by
    have hprod : ρb * Real.sqrt (64 * max Qbirth Qzero) ≤ 1 :=
      (le_div_iff₀ hRoot).mp (by simpa only [one_div] using hρRoot)
    have hprodSq : (ρb * Real.sqrt (64 * max Qbirth Qzero)) ^ 2 ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (mul_nonneg hρb.le (Real.sqrt_nonneg _)) hprod 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hQallPos.le)] at hprodSq
    nlinarith only [hprodSq]
  refine ⟨p₀, δb, ρb, εClass, κClass, κ, qcan, qs, Qbirth, max Qbirth Qzero,
    hReserveRadius, hReserveAccuracy, hReserveOrder, hReqOrder, hReserveScale,
    ⟨strongC1.{u} ε C1, strongC2.{u} ε C2 Cgrad, qh,
      one_le_strongC1 hstr.1 ε, hstr.2.1.trans (C2_le_strongC2 ε C2 Cgrad), le_rfl, le_rfl,
      hqh, ?_⟩,
    hfixed, hrc, hδb, hρb, hεClass, hεClass11, hκClass, hκ,
    hqcan, hqs, hqsC, hQbirth, rfl, hQzero.trans_le (le_max_right _ _),
    hcap, hrec, extension, ?_⟩
  · intro V IV pV records hVB hclass hrecHyp
    have hnc := enlarge V V.horizon (classNC V IV pV records hVB hclass)
    exact hX p₀ δb ρb haccS hradS hordS hδSB hρSB hrec V IV pV records hVB hclass hrecHyp hnc
      (control p₀ δb ρb hacc hrad hord hδAnalB hρAnalBound hrec
        V IV pV records hVB hclass hnc).1
  · intro V IV pV records hVB hclass
    have hnc := enlarge V V.horizon (classNC V IV pV records hVB hclass)
    exact ⟨hnc, control p₀ δb ρb hacc hrad hord hδAnalB hρAnalBound hrec
      V IV pV records hVB hclass hnc⟩

theorem exists_prepared_class_distance_order
    (Dstar εReserve : ℝ) (mmod : ℕ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve)
    (Cdist : ℝ≥0)
    (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ)
    (prepareClass : Surgery.PreparedDistanceClassProvider.{u} fixed recenter Cdist)
    (ε C1 C2 C1s C2s Cs τmin Cbirth : ℝ) (Ctime Cgrad : ℝ≥0) (hε : 0 < ε)
    (hstr : 1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 0 < τmin ∧ ε ≤ εStrong.{u})
    (analytic :
      ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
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
        Surgery.NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ Qzero : ℝ, 0 < Qzero ∧
      (∀ (V : EventData.ObservedHistory.{u}), InitialIdentification P g V →
        ∀ y : (V.stage 0).Carrier, metricScalarAt (V.initialMetric 0) y < Qzero) ∧
    ∀ B : ℝ, 0 < B →
    ∃ (p₀ : CutoffParameters) (δb ρb εClass κClass κ qcan qs Qbirth Qall : ℝ),
      Dstar ≤ p₀.modelRadius ∧ p₀.modelAccuracy ≤ εReserve ∧
      2 ≤ p₀.modelOrder ∧ mmod ≤ p₀.modelOrder ∧ 32 * Qall * ρb ^ 2 ≤ 1 ∧
      (∃ C1h C2h qh : ℝ, 1 ≤ C1h ∧ 1 ≤ C2h ∧ C1h ≤ strongC1.{u} ε C1 ∧
        C2h ≤ strongC2.{u} ε C2 Cgrad ∧ qs ≤ qh ∧
        ∀ (V : RetainedCoreHistory.{u}) (_IV : InitialIdentification P g V.toHistory)
          (pV : CutoffParameters)
          (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
          V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily p₀ δb ρb records →
          RecordHypFar (5 / 4) V records →
          V.EventSlabsStronglyCanonicalFull ε ε C1h C2h qh (Fin.last V.eventCount) ∧
          ∀ hfinal : V.time (Fin.last V.eventCount) < V.horizon,
            V.StronglyCanonicalBeforeFull (Fin.last V.eventCount)
              ((V.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl) ε ε C1h C2h qh
              V.horizon) ∧
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ 0 < ρb ∧ 0 < εClass ∧ εClass < 1 / 11 ∧ 0 < κClass ∧ 0 < κ ∧
      0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
      max 1 (max qcan qs) ≤ Qbirth ∧ Qall = max Qbirth Qzero ∧ 0 < Qall ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      Surgery.PreparedGeometricObservationExtensionWithDistance Cdist P g B εClass κClass p₀ δb ρb ∧
      ∀ (V : RetainedCoreHistory.{u}) (_IV : InitialIdentification P g V.toHistory)
        (pV : CutoffParameters)
        (records : ∀ i : Fin V.eventCount, GeometricCutoffRecord V.toHistory i pV),
        V.horizon ≤ B → V.IsCanonicalCutoffRecordFamily p₀ δb ρb records →
        V.NoncollapsedBefore κ ε V.horizon ∧
        Surgery.NativeEstimates V ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad ∧
        ∀ t : Icc (0 : ℝ) V.toHistory.horizon,
          (t : ℝ) < V.horizon → V.time (V.toHistory.activeStage t) = (t : ℝ) →
          V.toHistory.activeStage t ≠ 0 →
          ∀ y : (V.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (V.initialMetric (V.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (V.initialMetric (V.toHistory.activeStage t))
              ε Cbirth (max Cbirth (Cgrad : ℝ)) y, W.capTubeHasNeckChart ε := by
  exact @exists_prepared_class_native_order.{u}
    Dstar εReserve mmod hDstar hεReserve (fun K => ∀ i : Fin K.eventCount,
      (K.toHistory.event i).HasUniformDistanceScalar Cdist) fixed recenter
    prepareClass.toNative ε C1 C2 C1s C2s Cs τmin Cbirth Ctime Cgrad hε hstr analytic P g

end DifferentialGeometry.RicciFlow.LongTime.History
