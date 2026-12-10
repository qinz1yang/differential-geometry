module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepOfAstra
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.HamiltonIveyComparison

@[expose] public section

section ReserveByPointSource

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_blockSteps_byPoint (Dstar : ℝ) (hDstar : 0 < Dstar) (cMax : ℝ)
    (hcMax : 0 < cMax) :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧ ∃ C : ClosedBirthConstants,
    C.epsilon ≤ DifferentialGeometry.RicciFlow.LongTime.εStrong.{u} ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (εReserve : ℝ), 0 < εReserve →
    ∃ (pBase : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pBase C P g 1),
      prepared.parameters = pBase ∧ prepared.HasDistanceExtension Cdist ∧
      prepared.HasReserveQuality Dstar εReserve ∧
      ∀ j : ℕ, BlockStep pBase C P g Cdist cMax Dstar εReserve j := by
  obtain ⟨Cdist, hCdist, fixed, recenter, C, hεs, -, prepareClass, analytic, -⟩ :=
    exists_closedBirthConstants_strong.{u} Dstar 1 hDstar one_pos
  refine ⟨Cdist, hCdist, C, hεs, fun P g εReserve hεReserve => ?_⟩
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
  exact ⟨pBase, prepared, rfl, extension,
    ⟨hDReserve, hεReserveBound, hmReserve, hscaleReserve⟩,
    blockStep_of_astra Dstar εReserve hDstar hεReserve Cdist cMax hcMax hprep analytic⟩

theorem pBase_bounds_of_reserve {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {prepared : History.ClosedBirthPreparedClass pBase C P g 1}
    {Dstar εReserve : ℝ} (hbase : prepared.parameters = pBase)
    (hres : prepared.HasReserveQuality Dstar εReserve) :
    pBase.modelAccuracy ≤ εReserve ∧ Dstar ≤ pBase.modelRadius ∧ 2 ≤ pBase.modelOrder := by
  obtain ⟨hD, hε, hm, -⟩ := hres
  rw [hbase] at hD hε hm
  exact ⟨hε, hD, hm⟩

theorem a12_of_astra_byPoint (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (Dstar : ℝ) (hDstar : 0 < Dstar) (cMax : ℝ) (hcMax : 0 < cMax)
    (εReq : ClosedBirthConstants → ℝ) (hεReq : ∀ C, 0 < εReq C)
    (hS8 : ∀ (Cdist : ℝ≥0) (C : ClosedBirthConstants) (pBase : CutoffParameters)
      (X₀ : BlockState pBase C P g 0),
      pBase.modelAccuracy ≤ εReq C → Dstar ≤ pBase.modelRadius → 2 ≤ pBase.modelOrder →
      Inv Cdist cMax Dstar (εReq C) X₀ → X₀.history = RetainedCoreHistory.atZero P g →
      X₀.radius ≤ 1 →
      ∀ T : BlockTower pBase C P g Cdist cMax Dstar (εReq C), T.block 0 = X₀ →
        ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = T.toChain.tower →
          LargerBallScalarLargeSupply F (chainDiagonal T.toChain).delta
            (diagonalAccuracy (chainDiagonal T.toChain).delta)) :
    (∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Set.Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ) := by
  obtain ⟨Cdist, -, C, -, hmake⟩ := exists_blockSteps_byPoint.{u} Dstar hDstar cMax hcMax
  obtain ⟨pBase, prepared, hbase, hdist, hres, hstep⟩ := hmake P g (εReq C) (hεReq C)
  obtain ⟨hacc, hrad, hord⟩ := pBase_bounds_of_reserve hbase hres
  obtain ⟨X₀, hX₀, hhist, hrad₀⟩ :=
    exists_inv_base Cdist cMax Dstar (εReq C) hcMax prepared hbase hdist hres
  exact a12_of_blockSteps P g pBase C Cdist cMax Dstar (εReq C) X₀ hX₀ hhist hrad₀ hstep
    (hS8 Cdist C pBase X₀ hacc hrad hord hX₀ hhist hrad₀)

end DifferentialGeometry.RicciFlow.LongTime
end
end ReserveByPointSource

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def coarsenRecords {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {D : ℝ} {m : ℕ} (hD : 0 < D)
    (hDq : D ≤ q.modelRadius) (hm : m ≤ q.modelOrder) (records : CutoffRecords F q)
    (hwin : ∀ n i b, ((records n i).static b).hasCanonicalWindow) :
    CutoffRecords F (q.withModelWindow D m q.modelAccuracy hD q.modelAccuracy_pos) :=
  fun n i => (records n i).restrictModelWindow (hwin n i) hD hDq hm le_rfl

theorem coarsenRecords_window {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {D : ℝ} {m : ℕ} (hD : 0 < D)
    (hDq : D ≤ q.modelRadius) (hm : m ≤ q.modelOrder) (records : CutoffRecords F q)
    (hwin : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1) :
    ∀ n i b, ((coarsenRecords hD hDq hm records hwin n i).static b).hasCanonicalWindow :=
  fun n i b => (records n i).hasCanonicalWindow_restrictModelWindow (hwin n i) hD hDq hm
    le_rfl hcap b

theorem exists_uniform_stageDegreeBound (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) :
    ∃ N : ℕ, 0 < N ∧ ∀ {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ) (j),
      DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N := by
  obtain ⟨N, hN, hb⟩ := DifferentialGeometry.RicciFlow.Surgery.initial_finite_freeFactor_bound P
  exact ⟨N, hN, fun F n j => DifferentialGeometry.RicciFlow.Surgery.stage_degree_of_freeFactor_ancestry N hb
    (fun q => DifferentialGeometry.RicciFlow.Surgery.retained_history_freeFactor (F.tower.history n) (F.tower.initial n) j
      q)⟩

theorem localKappaWindow_zero_of_narrowTuple_records_ge (D : ℝ)
    (hD : 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ D) (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
      {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {q : CutoffParameters} {A : ℝ}, 0 < A →
      D ≤ q.modelRadius → q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder →
      ∀ records : CutoffRecords F q,
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) →
      AntitoneOn q.neckRadius (Ici 0) →
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 →
      (∀ n j, DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N) →
      LargerBallAccuracySupply δ α → LocalKappaWideSupply F δ α q.neckRadius →
      ∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt F (fun _ => 0) A κ'' := by
  obtain ⟨ε₀, hε₀, hE⟩ := localKappaWindow_zero_of_narrowTuple_records.{u} D hD ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F δ α q A hA hDq hacc hord records hwin hanti hcanon hdeg hS7 hwide
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  have hDpos : 0 < D := by linarith
  have hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1 := by linarith
  exact hE (q := q.withModelWindow D 2 q.modelAccuracy hDpos q.modelAccuracy_pos) hA rfl
    hacc le_rfl (coarsenRecords hDpos hDq hord records hwin)
    (coarsenRecords_window hDpos hDq hord records hwin hcap) hanti hcanon hdeg hS7 hwide

theorem rawSurgery_ext {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F F' : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (h : F.tower = F'.tower) : F = F' := by
  cases F
  cases F'
  cases h
  rfl

theorem localKappaWindow_of_chain (D : ℝ) (hD : 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ D)
    (C : ClosedBirthConstants) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {pBase : CutoffParameters} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
      (S : History.PreparedSpatialChain pBase C P g), D ≤ pBase.modelRadius →
      pBase.modelAccuracy ≤ ε₀ → 2 ≤ pBase.modelOrder →
      (∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ) (j),
        DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N) →
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = S.tower ∧
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) ∧
        (LocalKappaWideSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius →
          ∀ A : ℝ, 0 < A → ∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt F (fun _ => 0) A κ'') := by
  obtain ⟨ε₀, hε₀, hE⟩ := localKappaWindow_zero_of_narrowTuple_records_ge.{u} D hD
    C.epsilon (max C.C1s C.Cbirth) (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro pBase P g S hDp hacc hord hdeg
  obtain ⟨F, q, κ, records, hTower, ⟨-, hrad, hordq, haccq, -⟩, hκ, hκanti, hδanti, hρanti,
    hpref, -, hcan, hwin, hnc, -, hδlim, hrecent⟩ := S.exists_surgery_with_spatial_control_and_decay
  have hconst := canonicalConstantsSupply_of_closedBirthConstants C
  have hsup := supplies_of_astra F q κ records C.epsilon (max C.C1s C.Cbirth)
    (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) hconst hκ hκanti hδanti hρanti hcan hwin hnc hδlim
    hrecent
  refine ⟨F, q, hTower, fun t ht => ?_, fun hwide A hA => ?_⟩
  · have hmem : t ∈ Icc (0 : ℝ) (Nat.ceil t : ℝ) := ⟨ht, Nat.le_ceil t⟩
    exact ⟨(hpref (Nat.ceil t) t hmem).1, (hpref (Nat.ceil t) t hmem).2.1⟩
  · have hDq : D ≤ q.modelRadius := by
      rw [hrad]
      exact hDp
    have haccQ : q.modelAccuracy ≤ ε₀ := by
      rw [haccq]
      exact hacc
    have hordQ : 2 ≤ q.modelOrder := by
      rw [hordq]
      exact hord
    exact hE hA hDq haccQ hordQ records hwin hρanti hcan (hdeg F) hsup.2.2.2.2.2.2.1 hwide

theorem a12_of_astra_byPoint_window (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (Dstar : ℝ) (hD : 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ Dstar) (cMax : ℝ) (hcMax : 0 < cMax)
    (εK : ClosedBirthConstants → ℝ) (hεK : ∀ C, 0 < εK C)
    (hK : ∀ {pBase : CutoffParameters} {C : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      (q : CutoffParameters), F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pBase.modelAccuracy ≤ εK C → Dstar ≤ pBase.modelRadius → 2 ≤ pBase.modelOrder →
      LocalKappaWideSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius)
    (hclosure : ∀ {pBase : CutoffParameters} {C : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      F.tower = S.tower → pBase.modelAccuracy ≤ εK C → Dstar ≤ pBase.modelRadius →
      2 ≤ pBase.modelOrder →
      (∀ A : ℝ, 0 < A → ∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt F (fun _ => 0) A κ'') →
      LargerBallScalarLargeSupply F (chainDiagonal S).delta
        (diagonalAccuracy (chainDiagonal S).delta)) :
    (∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Set.Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ) := by
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  have hDstar : 0 < Dstar := by linarith
  obtain ⟨N, hN, hdegN⟩ := exists_uniform_stageDegreeBound.{u} P
  have hex := fun C : ClosedBirthConstants => localKappaWindow_of_chain.{u} Dstar hD C N hN
  let ε₀ : ClosedBirthConstants → ℝ := fun C => Classical.choose (hex C)
  have hε₀ : ∀ C, 0 < ε₀ C := fun C => (Classical.choose_spec (hex C)).1
  refine a12_of_astra_byPoint P g Dstar hDstar cMax hcMax (fun C => min (εK C) (ε₀ C))
    (fun C => lt_min (hεK C) (hε₀ C)) ?_
  intro Cdist C pBase X₀ hacc hrad hord _ _ _ T _ F hF
  have hacc₁ : pBase.modelAccuracy ≤ εK C := hacc.trans (min_le_left _ _)
  have hacc₂ : pBase.modelAccuracy ≤ ε₀ C := hacc.trans (min_le_right _ _)
  obtain ⟨F₀, q, hF₀, hq, himp⟩ := (Classical.choose_spec (hex C)).2 T.toChain hrad hacc₂ hord
    (fun F' n j => hdegN F' n j)
  have hFF : F = F₀ := DifferentialGeometry.RicciFlow.LongTime.rawSurgery_ext (hF.trans hF₀.symm)
  have hwin := himp (hK T.toChain F₀ q hF₀ hq hacc₁ hrad hord)
  rw [← hFF] at hwin
  exact hclosure T.toChain F hF hacc₁ hrad hord hwin

end DifferentialGeometry.RicciFlow.LongTime
