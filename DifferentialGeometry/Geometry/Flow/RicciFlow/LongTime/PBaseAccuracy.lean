module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PBase

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_prepared_spatial_chains_from_initial_with_prescribed_accuracy
    (εR : ClosedBirthConstants → ∀ P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}, P.Metric → ℝ)
    (hεR : ∀ C P g, 0 < εR C P g) :
    ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (C : ClosedBirthConstants),
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric),
    ∃ (pBase : CutoffParameters) (base : History.PreparedSpatialState pBase C P g 0 1),
      pBase.fixed = fixed ∧ ModelConstraintsSupply pBase εProf.{u} ∧
      pBase.modelAccuracy ≤ εR C P g ∧ capWindowRadius + 1 ≤ pBase.modelRadius ∧
      base.history = RetainedCoreHistory.atZero P g ∧ base.radius ≤ 1 ∧
      ∀ (budget : ∀ (n : ℕ)
      (L : History.PreparedSpatialState pBase C P g (preparedSpatialHorizon n) ((3 : ℝ) ^ n)),
      History.ClosedBirthPreparedClass pBase C
        (L.native.stage (Fin.last L.native.eventCount))
        (L.native.initialMetric (Fin.last L.native.eventCount))
        ((3 : ℝ) ^ (n + 1) - L.history.time (Fin.last L.history.eventCount)) → ℝ → ℝ),
      (∀ n L future r, 0 < budget n L future r) →
    ∃ S : History.PreparedSpatialChain pBase C P g,
      S.state 0 = base ∧
      ∀ n, ∃ (future : History.ClosedBirthPreparedClass pBase C
          ((S.state n).native.stage (Fin.last (S.state n).native.eventCount))
          ((S.state n).native.initialMetric (Fin.last (S.state n).native.eventCount))
          ((3 : ℝ) ^ (n + 1) -
            (S.state n).history.time (Fin.last (S.state n).history.eventCount))) (r : ℝ),
        0 < r ∧ (S.state (n + 1)).radius = r ∧
        HEq (S.state (n + 1)).prepared future ∧ S.accuracy n ≤ budget n (S.state n) future r := by
  have hD : 0 < capWindowRadius + 1 := by
    have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    unfold capWindowRadius
    positivity
  obtain ⟨Cdist, hCdist, fixed, recenter, C, hεs, -, prepareClass, analytic, -⟩ :=
    exists_closedBirthConstants_strong.{u} (capWindowRadius + 1) 1 hD one_pos
  refine ⟨fixed, C, fun P g => ?_⟩
  have hεRes : 0 < min εProf.{u} (εR C P g) := lt_min εProf_pos (hεR C P g)
  obtain ⟨Qzero, hQzero, zeroBound, prepareInitial⟩ :=
    Noncollapsing.exists_prepared_closed_birth_class_before_quality_with_distance_scalars_with_reserve_quality
      (capWindowRadius + 1) (min εProf.{u} (εR C P g)) hD hεRes Cdist fixed recenter
      prepareClass C.epsilon C.C1 C.C2 C.C1s C.C2s C.Cs C.tauMin C.Cbirth C.Ctime C.Cgrad
      C.epsilon_pos ⟨C.C1_ge_one, C.C2_ge_one, C.C1spatial_ge_one, C.C2spatial_ge_one, C.tauMin_pos, hεs⟩
      analytic P g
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
  have hprepared : prepared.HasDistanceExtension Cdist := extension
  have hprep : PreparedDistanceClassProvider.{u} pBase.fixed pBase.recenterConstant Cdist := by
    rw [hfixed, hrc]
    exact prepareClass
  obtain ⟨base, hDistance, hS⟩ :=
    History.PreparedSpatial.exists_prepared_spatial_base_with_distance_scalars Cdist pBase C P g prepared rfl hprepared
  rcases hS with ⟨hbase, _, _, _, _, _, _, _, _, _, hrbase, _, _⟩
  obtain ⟨hprof, hrad⟩ := modelConstraints_capRadius_of_reserve prepared rfl
    ⟨hDReserve, hεReserveBound.trans (min_le_left _ _), hmReserve, hscaleReserve⟩
  refine ⟨pBase, base, hfixed, hprof, hεReserveBound.trans (min_le_right _ _), hrad, hbase,
    hrbase, ?_⟩
  intro budget hbudget
  obtain ⟨S, hS0, -, hfut⟩ := History.PreparedSpatial.exists_prepared_spatial_chain_with_distance_scalars Cdist pBase C
    hprep analytic base hbase hDistance hrbase budget hbudget
  exact ⟨S, hS0, hfut⟩

end DifferentialGeometry.RicciFlow.LongTime
