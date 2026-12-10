module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ConstantsTable
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PBaseCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepOfAstra
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DecoupledAncientWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.GeometricObservationFineQualityPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.DistanceBase
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.ReserveQualityData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Noncollapsing.PreparedOverlapExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.NativeObservationCertificates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IdentifiedHistoryPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniformBirthSpatialCanonicalWitnessPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniformObservationEstimates
import all DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.ReserveQualityData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial (reserve_quality_of_same_prepared_class)

theorem exists_closedBirthConstants_strong_accuracy
    (Dstar εReserve εP6 : ℝ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve)
    (hεP6 : 0 < εP6) :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ) (C : ClosedBirthConstants),
      C.epsilon ≤ εP6 ∧ C.epsilon ≤ εStrong.{u} ∧
      (4 ≤ recenter ∧ ∃ (A : ℝ) (hA : 0 < A),
        fixed = DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold.ofCollarLength A hA ∧
        StandardCap.StaticCollarAdmits.{0, 0, u} A hA) ∧
      PreparedDistanceClassProvider.{u} fixed recenter Cdist ∧
      (∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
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
        NativeEstimates K C.epsilon C.C1 C.C2 C.C1s C.C2s qcan qs C.tauMin C.Ctime C.Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              C.epsilon C.Cbirth (max C.Cbirth (C.Cgrad : ℝ)) y, W.capTubeHasNeckChart C.epsilon) ∧
      ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric),
      ∃ (pBase : CutoffParameters)
        (prepared : History.ClosedBirthPreparedClass pBase C P g 1)
        (S : History.PreparedSpatialState pBase C P g 0 1),
        prepared.HasReserveQuality Dstar εReserve ∧
        S.prepared.HasReserveQuality Dstar εReserve ∧
        pBase.fixed = fixed ∧ pBase.recenterConstant = recenter ∧
        prepared.parameters = pBase ∧ prepared.HasDistanceExtension Cdist ∧
        S.DistanceData Cdist ∧
        S.history = RetainedCoreHistory.atZero P g ∧
        HEq S.initial (InitialIdentification.atZero P g) ∧
        S.nativeStage = P ∧ HEq S.nativeMetric g ∧
        S.native = RetainedCoreHistory.atZero P g ∧
        HEq S.nativeInitial (InitialIdentification.atZero P g) ∧
        S.nativeParameters = prepared.parameters ∧ HEq S.prepared prepared ∧
        S.shift = 0 ∧ S.offset = 0 ∧ S.radius ≤ 1 ∧
        S.parameters.delta = (fun _ => (1 : ℝ) / 2) ∧
        (∀ t : ℝ, S.parameters.neckRadius t = S.radius) := by
  obtain ⟨Cdist, hCdist, fixed, recenter, hrecenter, prepareClass⟩ :=
    exists_common_prepared_geometric_observation_extension_before_quality_with_distance_scalars.{u}
  obtain ⟨εbar, hεbar, uniform⟩ := exists_uniform_closed_birth_observation_estimate.{u}
  let ε : ℝ :=
    min (min (min (εbar / 2) (1 / 200)) coneAccuracy) (min εStrong.{u} εP6)
  have hε : 0 < ε :=
    lt_min (lt_min (lt_min (by positivity) (by norm_num)) coneAccuracy_pos)
      (lt_min fullNeckAccuracy_pos hεP6)
  have hε100 : ε < 1 / 100 :=
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt
      (by norm_num)
  have hε11 : ε < 1 / 11 := hε100.trans (by norm_num)
  have hεbar' : ε ≤ εbar :=
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans (by linarith)
  have hεcone : ε ≤ coneAccuracy := (min_le_left _ _).trans (min_le_right _ _)
  have hstrong : ε ≤ εStrong.{u} := (min_le_right _ _).trans (min_le_left _ _)
  have hP6 : ε ≤ εP6 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C1, C2, C1s, C2s, Cs, τmin, Cbirth, Ctime, Cgrad,
    hC1, hC2, hC1s, hC2s, hCs, hτmin, hCbirth, analytic⟩ :=
    uniform ε hε hε11 hεbar'
  let C : ClosedBirthConstants := {
    epsilon := ε
    C1 := C1
    C2 := C2
    C1s := C1s
    C2s := C2s
    Cs := Cs
    tauMin := τmin
    Cbirth := Cbirth
    Ctime := Ctime
    Cgrad := Cgrad
    epsilon_pos := hε
    epsilon_small := hε100
    C1_ge_one := hC1
    C2_ge_one := hC2
    C1spatial_ge_one := hC1s
    C2spatial_ge_one := hC2s
    Cs_ge_one := hCs
    tauMin_pos := hτmin
    Cbirth_ge_one := hCbirth
    epsilon_cone := hεcone }
  refine ⟨Cdist, hCdist, fixed, recenter, C, hP6, hstrong, hrecenter,
    prepareClass, analytic, ?_⟩
  intro P g
  obtain ⟨Qzero, hQzero, zeroBound, prepareInitial⟩ :=
    Noncollapsing.exists_prepared_closed_birth_class_before_quality_with_distance_scalars_with_reserve_quality
      Dstar εReserve hDstar hεReserve
      Cdist fixed recenter prepareClass
      ε C1 C2 C1s C2s Cs τmin Cbirth Ctime Cgrad hε
      ⟨hC1, hC2, hC1s, hC2s, hτmin, hstrong⟩ analytic P g
  obtain ⟨pBase, δb, ρb, εClass, κClass, κ, qcan, qs, Qbirth, Qall,
    hDReserve, hεReserveBound, hmReserve, hscaleReserve, hStrong,
    hfixed, hrc, hδb, hρb, hεClass, hεClass11, hκClass, hκ,
    hqcan, hqs, hqsC, hQbirth, hQall, hQallPos,
    hcap, hrec, extension, control⟩ := prepareInitial 1 one_pos
  obtain ⟨C1h, C2h, qh, hC1h, hC2h, hC1hb, hC2hb, hqh, hStrongV⟩ := hStrong
  let prepared : History.ClosedBirthPreparedClass pBase C P g 1 := {
    parameters := pBase
    deltaBound := δb
    radiusBound := ρb
    epsilonClass := εClass
    kappaClass := κClass
    kappa := κ
    qcan := qcan
    qs := qs
    Qzero := Qzero
    Qbirth := Qbirth
    Qall := Qall
    fixed_eq := rfl
    recenter_eq := rfl
    deltaBound_pos := hδb
    radiusBound_pos := hρb
    epsilonClass_pos := hεClass
    epsilonClass_small := hεClass11
    kappaClass_pos := hκClass
    kappa_pos := hκ
    qcan_pos := hqcan
    qcan_le_qs := hqs
    qs_le := hqsC
    Qzero_pos := hQzero
    Qbirth_ge := hQbirth
    Qall_eq := hQall
    Qall_pos := hQallPos
    modelRadius_bound := hcap
    recenter_bound := hrec
    zero_bound := zeroBound
    extension := extension.forget
    control := control
    epsilon_strong := hstrong
    eventSlabRadiusCoefficient := C1h
    eventSlabScalarComparison := C2h
    qStrong := qh
    eventSlabRadiusCoefficient_ge_one := hC1h
    eventSlabScalarComparison_ge_one := hC2h
    eventSlabRadiusCoefficient_le := hC1hb
    eventSlabScalarComparison_le := hC2hb
    qs_le_qStrong := hqh
    strongControl := hStrongV }
  have hquality : prepared.HasReserveQuality Dstar εReserve :=
    ⟨hDReserve, hεReserveBound, hmReserve, hscaleReserve⟩
  have hprepared : prepared.HasDistanceExtension Cdist := extension
  obtain ⟨S, hDistance, hS⟩ :=
    History.PreparedSpatial.exists_prepared_spatial_base_with_distance_scalars Cdist pBase C P g prepared rfl hprepared
  have hSquality : S.prepared.HasReserveQuality Dstar εReserve := by
    rcases hS with ⟨_, _, hStage, hMetric, _, _, _, hPrepared, hShift, _⟩
    exact reserve_quality_of_same_prepared_class hStage.symm hMetric.symm
      (by rw [hShift, sub_zero]) hPrepared.symm hquality
  exact ⟨pBase, prepared, S, hquality, hSquality,
    hfixed, hrc, rfl, hprepared, hDistance, hS⟩

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def epsW : ℝ := (EventData.ObservedHistory.ancientWitness_decoupled.{u}).choose

theorem epsW_pos : 0 < epsW.{u} :=
  (EventData.ObservedHistory.ancientWitness_decoupled.{u}).choose_spec.1

theorem exists_blockSteps_byPointCollarAcc (Dstar : ℝ) (hDstar : 0 < Dstar) (cMax : ℝ)
    (hcMax : 0 < cMax) (εcap : ℝ) (hεcap : 0 < εcap) :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧ ∃ C : ClosedBirthConstants,
    C.epsilon ≤ εStrong.{u} ∧ C.epsilon ≤ εcap ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (εReserve : ℝ), 0 < εReserve →
    ∃ (pBase : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pBase C P g 1),
      prepared.parameters = pBase ∧ prepared.HasDistanceExtension Cdist ∧
      prepared.HasReserveQuality Dstar εReserve ∧
      collarAdmitsAllOrders.{u} pBase.fixed.collarLength pBase.fixed.collar_pos ∧
      ∀ j : ℕ, BlockStep pBase C P g Cdist cMax Dstar εReserve j := by
  obtain ⟨Cdist, hCdist, fixed, recenter, C, hεcap', hεs, ⟨-, A, hA, hfix, hcol⟩, prepareClass,
      analytic, -⟩ := exists_closedBirthConstants_strong_accuracy.{u} Dstar 1 εcap hDstar
      one_pos hεcap
  refine ⟨Cdist, hCdist, C, hεs, hεcap', fun P g εReserve hεReserve => ?_⟩
  obtain ⟨Qzero, hQzero, zeroBound, prepareInitial⟩ :=
    Noncollapsing.exists_prepared_closed_birth_class_before_quality_with_distance_scalars_with_reserve_quality
      Dstar εReserve hDstar hεReserve Cdist fixed recenter prepareClass
      C.epsilon C.C1 C.C2 C.C1s C.C2s C.Cs C.tauMin C.Cbirth C.Ctime C.Cgrad C.epsilon_pos
      ⟨C.C1_ge_one, C.C2_ge_one, C.C1spatial_ge_one, C.C2spatial_ge_one, C.tauMin_pos, hεs⟩ analytic P g
  obtain ⟨pBase, δb, ρb, εClass, κClass, κ, qcan, qs, Qbirth, Qall,
    hDReserve, hεReserveBound, hmReserve, hscaleReserve, hStrong,
    hfixed, hrc, hδb, hρb, hεClass, hεClass11, hκClass, hκ,
    hqcan, hqs, hqsC, hQbirth, hQall, hQallPos,
    hcap, hrec, extension, control⟩ := prepareInitial 1 one_pos
  obtain ⟨C1h, C2h, qh, hC1h, hC2h, hC1hb, hC2hb, hqh, hStrongV⟩ := hStrong
  let prepared : History.ClosedBirthPreparedClass pBase C P g 1 := {
    parameters := pBase
    deltaBound := δb
    radiusBound := ρb
    epsilonClass := εClass
    kappaClass := κClass
    kappa := κ
    qcan := qcan
    qs := qs
    Qzero := Qzero
    Qbirth := Qbirth
    Qall := Qall
    fixed_eq := rfl
    recenter_eq := rfl
    deltaBound_pos := hδb
    radiusBound_pos := hρb
    epsilonClass_pos := hεClass
    epsilonClass_small := hεClass11
    kappaClass_pos := hκClass
    kappa_pos := hκ
    qcan_pos := hqcan
    qcan_le_qs := hqs
    qs_le := hqsC
    Qzero_pos := hQzero
    Qbirth_ge := hQbirth
    Qall_eq := hQall
    Qall_pos := hQallPos
    modelRadius_bound := hcap
    recenter_bound := hrec
    zero_bound := zeroBound
    extension := extension.forget
    control := control
    epsilon_strong := hεs
    eventSlabRadiusCoefficient := C1h
    eventSlabScalarComparison := C2h
    qStrong := qh
    eventSlabRadiusCoefficient_ge_one := hC1h
    eventSlabScalarComparison_ge_one := hC2h
    eventSlabRadiusCoefficient_le := hC1hb
    eventSlabScalarComparison_le := hC2hb
    qs_le_qStrong := hqh
    strongControl := hStrongV }
  have hprep : PreparedDistanceClassProvider.{u} pBase.fixed pBase.recenterConstant Cdist := by
    rw [hfixed, hrc]
    exact prepareClass
  have hcollar : collarAdmitsAllOrders.{u} pBase.fixed.collarLength
      pBase.fixed.collar_pos := by
    subst hfixed
    exact collarAdmitsAllOrders_of_fixed_ofCollarLength
      ⟨A, hA, hfix, collarAdmitsAllOrders_of_staticCollarAdmits hcol⟩
  exact ⟨pBase, prepared, rfl, extension,
    ⟨hDReserve, hεReserveBound, hmReserve, hscaleReserve⟩, hcollar,
    blockStep_of_astra Dstar εReserve hDstar hεReserve Cdist cMax hcMax hprep analytic⟩

theorem hpbase_accuracy (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (εcap : ℝ)
    (hεcap : 0 < εcap) :
    ∃ (Cdist : ℝ≥0) (Γ : ClosedBirthConstants), Γ.epsilon ≤ εStrong.{u} ∧ Γ.epsilon ≤ εcap ∧
      ∀ εReserve : ℝ, 0 < εReserve →
      ∃ (pB : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pB Γ P g 1),
        prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
        prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
        collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
        ∀ j : ℕ, BlockStep pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve j := by
  have hD : 0 < capWindowRadius + 1 := by
    have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    unfold capWindowRadius
    positivity
  obtain ⟨Cdist, -, C, hεs, hεc, hmake⟩ :=
    exists_blockSteps_byPointCollarAcc.{u} (capWindowRadius + 1) hD 1 one_pos εcap hεcap
  exact ⟨Cdist, C, hεs, hεc, fun ε hε => hmake P g ε hε⟩

theorem hpbase_epsW (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (Cdist : ℝ≥0) (Γ : ClosedBirthConstants), Γ.epsilon ≤ εStrong.{u} ∧
      Γ.epsilon ≤ epsW.{u} ∧
      ∀ εReserve : ℝ, 0 < εReserve →
      ∃ (pB : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pB Γ P g 1),
        prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
        prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
        collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
        ∀ j : ℕ, BlockStep pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve j :=
  hpbase_accuracy P g epsW.{u} epsW_pos.{u}

theorem joint_gates_of_closedBirth {Γ : ClosedBirthConstants}
    (hs : Γ.epsilon ≤ εStrong.{u}) (hW : Γ.epsilon ≤ epsW.{u}) :
    0 < Γ.epsilon ∧ Γ.epsilon < 1 / 11 ∧ Γ.epsilon ≤ epsW.{u} ∧
      Γ.epsilon ≤ crossingWindowNeckAccuracy.{u} ∧ Γ.epsilon ≤ crossingNeckAccuracy.{u} ∧
      Γ.epsilon ≤ coneAccuracy := by
  obtain ⟨h11, hw, hn, hc⟩ := p6_accuracy_hyps_of_strong.{u} hs
  exact ⟨Γ.epsilon_pos, h11, hW, hw, hn, hc⟩

end DifferentialGeometry.RicciFlow.LongTime
