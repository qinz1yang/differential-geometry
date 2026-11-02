import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedBirthConstantsAccuracy
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ConstantsTable
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PBaseCollar
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepOfAstra
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DecoupledAncientWitness
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def epsW : ℝ := (ObservedHistory.ancientWitness_decoupled.{u}).choose

theorem epsW_pos : 0 < epsW.{u} :=
  (ObservedHistory.ancientWitness_decoupled.{u}).choose_spec.1

theorem exists_blockSteps_byPointCollarAcc (Dstar : ℝ) (hDstar : 0 < Dstar) (cMax : ℝ)
    (hcMax : 0 < cMax) (εcap : ℝ) (hεcap : 0 < εcap) :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧ ∃ C : ClosedBirthConstants,
    C.epsilon ≤ εStrong.{u} ∧ C.epsilon ≤ εcap ∧
    ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (εReserve : ℝ), 0 < εReserve →
    ∃ (pBase : CutoffParameters) (prepared : ClosedBirthPreparedClass pBase C P g 1),
      prepared.parameters = pBase ∧ prepared.HasDistanceExtension Cdist ∧
      prepared.HasReserveQuality Dstar εReserve ∧
      collarAdmitsAllOrders.{u} pBase.fixed.collarLength pBase.fixed.collar_pos ∧
      ∀ j : ℕ, BlockStep pBase C P g Cdist cMax Dstar εReserve j := by
  obtain ⟨Cdist, hCdist, fixed, recenter, C, hεcap', hεs, ⟨-, A, hA, hfix, hcol⟩, prepareClass,
      analytic, -⟩ := exists_closedBirthConstants_strong_accuracy.{u} Dstar 1 εcap hDstar
      one_pos hεcap
  refine ⟨Cdist, hCdist, C, hεs, hεcap', fun P g εReserve hεReserve => ?_⟩
  obtain ⟨Qzero, hQzero, zeroBound, prepareInitial⟩ :=
    exists_prepared_closed_birth_class_before_quality_with_distance_scalars_with_reserve_quality
      Dstar εReserve hDstar hεReserve Cdist fixed recenter prepareClass
      C.epsilon C.C1 C.C2 C.C1s C.C2s C.Cs C.tauMin C.Cbirth C.Ctime C.Cgrad C.epsilon_pos
      ⟨C.C1_ge_one, C.C2_ge_one, C.C1s_ge_one, C.C2s_ge_one, C.tauMin_pos, hεs⟩ analytic P g
  obtain ⟨pBase, δb, ρb, εClass, κClass, κ, qcan, qs, Qbirth, Qall,
    hDReserve, hεReserveBound, hmReserve, hscaleReserve, hStrong,
    hfixed, hrc, hδb, hρb, hεClass, hεClass11, hκClass, hκ,
    hqcan, hqs, hqsC, hQbirth, hQall, hQallPos,
    hcap, hrec, extension, control⟩ := prepareInitial 1 one_pos
  obtain ⟨C1h, C2h, qh, hC1h, hC2h, hC1hb, hC2hb, hqh, hStrongV⟩ := hStrong
  let prepared : ClosedBirthPreparedClass pBase C P g 1 := {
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

theorem hpbase_accuracy (P : OrientedThreeStage.{u}) (g : P.Metric) (εcap : ℝ)
    (hεcap : 0 < εcap) :
    ∃ (Cdist : ℝ≥0) (Γ : ClosedBirthConstants), Γ.epsilon ≤ εStrong.{u} ∧ Γ.epsilon ≤ εcap ∧
      ∀ εReserve : ℝ, 0 < εReserve →
      ∃ (pB : CutoffParameters) (prepared : ClosedBirthPreparedClass pB Γ P g 1),
        prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
        prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
        collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
        ∀ j : ℕ, BlockStep pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve j := by
  have hD : 0 < capWindowRadius + 1 := by
    have hte := StandardCap.transitionEnd_pos
    unfold capWindowRadius
    positivity
  obtain ⟨Cdist, -, C, hεs, hεc, hmake⟩ :=
    exists_blockSteps_byPointCollarAcc.{u} (capWindowRadius + 1) hD 1 one_pos εcap hεcap
  exact ⟨Cdist, C, hεs, hεc, fun ε hε => hmake P g ε hε⟩

theorem hpbase_epsW (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (Cdist : ℝ≥0) (Γ : ClosedBirthConstants), Γ.epsilon ≤ εStrong.{u} ∧
      Γ.epsilon ≤ epsW.{u} ∧
      ∀ εReserve : ℝ, 0 < εReserve →
      ∃ (pB : CutoffParameters) (prepared : ClosedBirthPreparedClass pB Γ P g 1),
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
