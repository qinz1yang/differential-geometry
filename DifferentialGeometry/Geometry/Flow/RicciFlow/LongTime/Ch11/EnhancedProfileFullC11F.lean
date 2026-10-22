import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileDefsC11E

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def FrontierCollarSupplyFull_C11F {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) : Prop :=
  ∀ (s : RegularSlice F.observation) (pp : CutoffParameters),
    pp.delta = q.delta → pp.neckRadius = q.neckRadius →
    pp.fixed = q.fixed → pp.recenterConstant = q.recenterConstant →
    StandardCap.transitionEnd + 3 < pp.modelRadius → pp.modelAccuracy ≤ 3 / 4 →
    4 ≤ pp.modelOrder →
    ∀ (i : Fin (sliceHistoryR_C11E F s).eventCount)
      (R : GeometricCutoffRecord (sliceHistoryR_C11E F s).toHistory i pp),
      (∀ b, linkedCanonicalWindow_C11E (R.static b)) →
      ∀ y ∈ frontier (range ((sliceHistoryR_C11E F s).toHistory.event i).oldOutput),
        ∃ (b : ((sliceHistoryR_C11E F s).toHistory.event i).RetainedBoundaryIndex)
          (c : neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 ∧
            (R.static b).inclusion ((R.static b).witness.retained c) = y

theorem frontierCollarSupply_of_full_C11F {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (h : FrontierCollarSupplyFull_C11F F q) : FrontierCollarSupply_C11E F q :=
  ⟨3 / 4, 0, by norm_num, fun s _ pp j R hd hn hf hr hacc hord hrad hlink =>
    h s pp hd hn hf hr hrad hacc hord j R hlink⟩

def StrongCanonicalSupplyV1_C11F {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ρ : ℝ → ℝ) (ε C1 C2 : ℝ) : Prop :=
  ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
    ∀ x : s.stage.Carrier,
    ∀ hR : (ρ s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
    ∃ W : SpatialCanonicalWitness s.metric ε C1 C2 x,
      W.capTubeHasNeckChart ε ∧
      ∀ nk, W.alternative = SpatialCanonicalAlternative.neck nk →
        ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
          (S : SolutionOn (I := ThreeModel) (M := U)
            (RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
              (sub_le_self _ (inv_nonneg.mpr
                (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le)))),
          IsSolutionOn S ∧ S.base.metric s.time = s.metric.restrictOpen U ∧
          Nonempty (StrongNeck S ε ⟨x, hxU⟩ s.time)

theorem strongCanonicalSupplyV1_of_v2_C11F {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε C1 C2 : ℝ}
    (h : StrongCanonicalSupplyV2_C11E F ρ ε C1 C2) : StrongCanonicalSupplyV1_C11F F ρ ε C1 C2 := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun s hs x hR => ?_⟩
  obtain ⟨W, hW, hneck⟩ := hT s hs x hR
  refine ⟨W, hW, fun nk hnk => ?_⟩
  obtain ⟨U, hxU, -, -, S, -, hS, -, hbase, hstrong⟩ := hneck nk hnk
  exact ⟨U, hxU, S, hS, hbase, hstrong⟩

theorem heps_of_coneEpsilon_C11F {ε : ℝ} (h : ConeEpsilonSupply_C11E ε) :
    13000 * (13000 * ε) ≤
      min (neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64) := by
  have h' : ε ≤ min (neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) /
      (13000 * 13000) := h
  rw [le_div_iff₀ (by norm_num)] at h'
  linarith

section Profile

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

def RFCaFull_C11F (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  FrontierCollarSupplyFull_C11F F Hp.parameters

def StrongCanonicalV1_C11F (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  StrongCanonicalSupplyV1_C11F F Hp.parameters.neckRadius Hp.epsilon Hp.C1 Hp.C2

def CapWindowClause_C11F (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  ∀ (θ Dcap : ℝ), StandardCap.transitionEnd + 3 < Dcap → ∃ (Tc εc : ℝ), 0 < εc ∧
    ∀ s : RegularSlice F.observation, Tc ≤ s.time → ∀ T₀ : ℝ, Tc ≤ T₀ → T₀ ≤ s.time →
    ∀ (pp : CutoffParameters)
      (records : ∀ i : Fin (sliceHistoryR_C11E F s).eventCount,
        T₀ - θ ≤ (sliceHistoryR_C11E F s).time i.succ →
        GeometricCutoffRecord (sliceHistoryR_C11E F s).toHistory i pp),
      pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
      pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
      32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
      pp.modelAccuracy ≤ εc → 4 ≤ pp.modelOrder →
      (∀ i hi b, linkedCanonicalWindow_C11E ((records i hi).static b)) →
    ∀ (j : Fin (sliceHistoryR_C11E F s).eventCount)
      (hj : T₀ - θ ≤ (sliceHistoryR_C11E F s).time j.succ)
      (b : ((sliceHistoryR_C11E F s).toHistory.event j).RetainedBoundaryIndex) (z : ThreeBall),
      ∃ x : standardCapWindow pp.modelRadius, ‖x.val‖ < Dcap - 1 + 1 ∧
        ((records j hj).static b).window x =
          ((records j hj).static b).inclusion (((records j hj).static b).witness.cap z)

theorem capWindowClause_C11F (Hp : AnalyticSurgeryProfile F δ) : CapWindowClause_C11F Hp := by
  intro θ Dcap hD
  refine ⟨0, 1, one_pos, ?_⟩
  intro s _ T₀ _ _ pp records _ _ _ _ _ _ _ hlink j hj b z
  obtain ⟨-, -, -, -, -, -, -, h3, -, -⟩ := hlink j hj b
  obtain ⟨x, hx, hwin⟩ := h3 z
  exact ⟨x, by linarith, hwin⟩

def EnhancedFieldsFull_C11F (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0) : Prop :=
  P1_C11E Hp ∧ P2_C11E Hp Ctime ∧ P3_C11E Hp ∧ P4_C11E Hp ∧ P5Linked_C11E Hp ∧ P6_C11E Hp ∧
    StrongCanonicalSupply_C11E Hp ∧ CompatibleUpgradedCapRecords_C11E Hp ∧
    hprof_C11E Hp εProf_C11E.{u} ∧ RFCaFull_C11F Hp

end Profile

structure EnhancedSurgeryProfileFull_C11F {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) extends EnhancedSurgeryProfile_C11E F δ where
  frontier_collar_full : RFCaFull_C11F toAnalyticSurgeryProfile

def hasEnhancedAdmissibilityFull_C11F {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) : Prop :=
  Nonempty (EnhancedSurgeryProfileFull_C11F F δ)

section API

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem hasEnhancedAdmissibility_of_full_C11F (h : hasEnhancedAdmissibilityFull_C11F F δ) :
    hasEnhancedAdmissibility_C11E F δ :=
  let ⟨E⟩ := h
  ⟨E.toEnhancedSurgeryProfile_C11E⟩

theorem hasAnalyticAdmissibility_of_full_C11F (h : hasEnhancedAdmissibilityFull_C11F F δ) :
    hasAnalyticAdmissibility F δ :=
  hasAnalyticAdmissibility_of_enhanced_C11E (hasEnhancedAdmissibility_of_full_C11F h)

def EnhancedSurgeryProfileFull_C11F.ofFieldsFull (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0)
    (h : EnhancedFieldsFull_C11F Hp Ctime) : EnhancedSurgeryProfileFull_C11F F δ :=
  { toEnhancedSurgeryProfile_C11E := EnhancedSurgeryProfile_C11E.ofFields Hp Ctime
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
        frontierCollarSupply_of_full_C11F h.2.2.2.2.2.2.2.2.2⟩
    frontier_collar_full := h.2.2.2.2.2.2.2.2.2 }

theorem EnhancedSurgeryProfileFull_C11F.fieldsFull (E : EnhancedSurgeryProfileFull_C11F F δ) :
    EnhancedFieldsFull_C11F E.toAnalyticSurgeryProfile E.Ctime :=
  ⟨E.linked_windows, E.time_derivative, E.collar_window, E.epsilon_cone, E.late_linked_records,
    E.larger_ball_canonical, E.strong_canonical, E.compatible_cap_records, E.model_constraints,
    E.frontier_collar_full⟩

theorem hasEnhancedAdmissibilityFull_iff_C11F :
    hasEnhancedAdmissibilityFull_C11F F δ ↔
      ∃ (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0), EnhancedFieldsFull_C11F Hp Ctime :=
  ⟨fun ⟨E⟩ => ⟨E.toAnalyticSurgeryProfile, E.Ctime, E.fieldsFull⟩,
    fun ⟨Hp, Ctime, h⟩ => ⟨EnhancedSurgeryProfileFull_C11F.ofFieldsFull Hp Ctime h⟩⟩

theorem EnhancedSurgeryProfileFull_C11F.strongV1 (E : EnhancedSurgeryProfileFull_C11F F δ) :
    StrongCanonicalV1_C11F E.toAnalyticSurgeryProfile :=
  strongCanonicalSupplyV1_of_v2_C11F E.strong_canonical

theorem EnhancedSurgeryProfileFull_C11F.heps (E : EnhancedSurgeryProfileFull_C11F F δ) :
    13000 * (13000 * E.toAnalyticSurgeryProfile.epsilon) ≤
      min (neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64) :=
  heps_of_coneEpsilon_C11F E.epsilon_cone

end API

def A12EnhancedFullConclusion_C11F (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
    AntitoneOn δ (Ici 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
    hasEnhancedAdmissibilityFull_C11F F δ

def A12EnhancedFullStatement_C11F.{v} : Prop :=
  ∀ (P : OrientedThreeStage.{v}) (g : P.Metric), A12EnhancedFullConclusion_C11F P g

theorem a12EnhancedConclusion_of_full_C11F {P : OrientedThreeStage.{u}} {g : P.Metric}
    (h : A12EnhancedFullConclusion_C11F P g) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasEnhancedAdmissibility_C11E F δ :=
  let ⟨δ, F, ha, hd, hE⟩ := h
  ⟨δ, F, ha, hd, hasEnhancedAdmissibility_of_full_C11F hE⟩

end DifferentialGeometry.RicciFlow.LongTime
