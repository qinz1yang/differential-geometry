import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelConstants
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PreparedClosedBirthOrder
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

theorem exists_blockSteps_request (cMax : ℝ) (hcMax : 0 < cMax) (εcap : ℝ)
    (hεcap : 0 < εcap) :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧ ∃ C : ClosedBirthConstants,
    C.epsilon ≤ εStrong.{u} ∧ C.epsilon ≤ εcap ∧
    ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (Dstar : ℝ), 0 < Dstar →
    ∀ (Rmod : ℝ) (mmod : ℕ) (εReserve : ℝ), 0 < εReserve →
    ∃ (pBase : CutoffParameters) (prepared : ClosedBirthPreparedClass pBase C P g 1),
      prepared.parameters = pBase ∧ prepared.HasDistanceExtension Cdist ∧
      prepared.HasReserveQuality Dstar εReserve ∧
      Rmod ≤ pBase.modelRadius ∧ mmod ≤ pBase.modelOrder ∧
      collarAdmitsAllOrders.{u} pBase.fixed.collarLength pBase.fixed.collar_pos ∧
      ∀ j : ℕ, BlockStep pBase C P g Cdist cMax Dstar εReserve j := by
  obtain ⟨Cdist, hCdist, fixed, recenter, C, hεcap', hεs, ⟨-, A, hA, hfix, hcol⟩, prepareClass,
      analytic, -⟩ := exists_closedBirthConstants_strong_accuracy.{u} 1 1 εcap one_pos
      one_pos hεcap
  refine ⟨Cdist, hCdist, C, hεs, hεcap', fun P g Dstar hDstar Rmod mmod εReserve hεReserve => ?_⟩
  have hD' : 0 < max Dstar Rmod := hDstar.trans_le (le_max_left _ _)
  obtain ⟨Qzero, hQzero, zeroBound, prepareInitial⟩ :=
    exists_prepared_class_distance_order
      (max Dstar Rmod) εReserve mmod hD' hεReserve Cdist fixed recenter prepareClass
      C.epsilon C.C1 C.C2 C.C1s C.C2s C.Cs C.tauMin C.Cbirth C.Ctime C.Cgrad C.epsilon_pos
      ⟨C.C1_ge_one, C.C2_ge_one, C.C1s_ge_one, C.C2s_ge_one, C.tauMin_pos, hεs⟩ analytic P g
  obtain ⟨pBase, δb, ρb, εClass, κClass, κ, qcan, qs, Qbirth, Qall,
    hDReserve, hεReserveBound, hmReserve, hmReq, hscaleReserve, hStrong,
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
    ⟨(le_max_left _ _).trans hDReserve, hεReserveBound, hmReserve, hscaleReserve⟩,
    (le_max_right _ _).trans hDReserve, hmReq, hcollar,
    blockStep_of_astra Dstar εReserve hDstar hεReserve Cdist cMax hcMax hprep analytic⟩

def hasTwoLevelBaseParameters (εW Dstar : ℝ) (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (Cdist : ℝ≥0) (Γ Γf : ClosedBirthConstants), FineOf.{u} Γf Γ ∧
    Γ.epsilon ≤ εStrong.{u} ∧ Γ.epsilon ≤ εW ∧
    Γf.epsilon ≤ εStrong.{u} ∧ Γf.epsilon ≤ εW ∧
    ∀ (Rmod : ℝ) (mmod : ℕ) (εReserve : ℝ), 0 < εReserve →
    ∃ (pB : CutoffParameters) (prepared : ClosedBirthPreparedClass pB Γf P g 1),
      prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
      prepared.HasReserveQuality Dstar εReserve ∧
      Rmod ≤ pB.modelRadius ∧ mmod ≤ pB.modelOrder ∧
      collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
      ∀ j : ℕ, BlockStep pB Γf P g Cdist 1 Dstar εReserve j

theorem hpbaseTwoLevel_of_pos (P : OrientedThreeStage.{u}) (g : P.Metric) (εW : ℝ)
    (hεW : 0 < εW) (Dstar : ℝ) (hDstar : 0 < Dstar) :
    hasTwoLevelBaseParameters.{u} εW Dstar P g := by
  have hc0 : 0 < epsCoarse.{u} εW := epsCoarse_pos hεW
  have hc1 : epsCoarse.{u} εW < 1 / 100 :=
    (min_le_left _ _).trans_lt (by norm_num)
  have hccone : epsCoarse.{u} εW ≤ coneAccuracy :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hcs : epsCoarse.{u} εW ≤ εStrong.{u} :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcW : epsCoarse.{u} εW ≤ εW :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcap : 0 < min εW (p6FineEta (epsCoarse.{u} εW)) :=
    lt_min hεW (p6FineEta_pos hc0)
  obtain ⟨Cdist, -, Γf, hfs, hfcap, hmake⟩ := exists_blockSteps_request.{u} 1 one_pos _ hcap
  exact ⟨Cdist, coarsenTo.{u} Γf (epsCoarse.{u} εW) hc0 hc1 hccone, Γf,
    fineOf_coarsenTo Γf _ hc0 hc1 hccone (hfcap.trans (min_le_right _ _)), hcs, hcW, hfs,
    hfcap.trans (min_le_left _ _),
    fun Rmod mmod εReserve hεReserve => hmake P g Dstar hDstar Rmod mmod εReserve hεReserve⟩

theorem exists_twoLevelBaseParameters_of_positiveRadius (P : OrientedThreeStage.{u}) (g : P.Metric) (Dstar : ℝ)
    (hDstar : 0 < Dstar) : hasTwoLevelBaseParameters.{u} epsW.{u} Dstar P g :=
  hpbaseTwoLevel_of_pos P g epsW.{u} epsW_pos.{u} Dstar hDstar

theorem capWindowRadius_add_one_pos : 0 < capWindowRadius + 1 := by
  have hte := StandardCap.transitionEnd_pos
  unfold capWindowRadius
  positivity

theorem hpbaseTwoLevel_cap (P : OrientedThreeStage.{u}) (g : P.Metric) :
    hasTwoLevelBaseParameters.{u} epsW.{u} (capWindowRadius + 1) P g :=
  exists_twoLevelBaseParameters_of_positiveRadius P g _ capWindowRadius_add_one_pos

theorem twoLevelBaseParameters {εW : ℝ} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (h : hasTwoLevelBaseParameters.{u} εW (capWindowRadius + 1) P g) :
    HpbaseTwoLevel.{u} εW P g := by
  obtain ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, hmake⟩ := h
  refine ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, fun εReserve hεReserve => ?_⟩
  obtain ⟨pB, prepared, hbase, hdist, hres, -, -, hcollar, hstep⟩ := hmake 0 0 εReserve hεReserve
  exact ⟨pB, prepared, hbase, hdist, hres, hcollar, hstep⟩

theorem hmake_request (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (Cdist : ℝ≥0) (Γ Γf : ClosedBirthConstants), FineOf.{u} Γf Γ ∧
    Γ.epsilon ≤ εStrong.{u} ∧ Γ.epsilon ≤ epsW.{u} ∧
    Γf.epsilon ≤ εStrong.{u} ∧ Γf.epsilon ≤ epsW.{u} ∧
    ∀ (Rmod : ℝ) (mmod : ℕ) (εReserve : ℝ), 0 < εReserve →
    ∃ (pB : CutoffParameters) (prepared : ClosedBirthPreparedClass pB Γf P g 1),
      (prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
        prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
        collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
        ∀ j : ℕ, BlockStep pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve j) ∧
      (pB.modelAccuracy ≤ εReserve ∧ capWindowRadius + 1 ≤ pB.modelRadius ∧
        2 ≤ pB.modelOrder) ∧
      Rmod ≤ pB.modelRadius ∧ mmod ≤ pB.modelOrder := by
  obtain ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, hmake⟩ := hpbaseTwoLevel_cap.{u} P g
  refine ⟨Cdist, Γ, Γf, hfine, h1, h2, h3, h4, fun Rmod mmod εReserve hεReserve => ?_⟩
  obtain ⟨pB, prepared, hbase, hdist, hres, hR, hm, hcollar, hstep⟩ :=
    hmake Rmod mmod εReserve hεReserve
  exact ⟨pB, prepared, ⟨hbase, hdist, hres, hcollar, hstep⟩,
    pBase_bounds_of_reserve hbase hres, hR, hm⟩

end DifferentialGeometry.RicciFlow.LongTime
