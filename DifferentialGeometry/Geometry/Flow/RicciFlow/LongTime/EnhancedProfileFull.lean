module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def FrontierCollarSupplyFull {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) : Prop :=
  ∀ (s : RegularSlice F.observation) (pp : CutoffParameters),
    pp.delta = q.delta → pp.neckRadius = q.neckRadius →
    pp.fixed = q.fixed → pp.recenterConstant = q.recenterConstant →
    DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < pp.modelRadius → pp.modelAccuracy ≤ 3 / 4 →
    4 ≤ pp.modelOrder →
    ∀ (i : Fin (sliceHistoryR F s).eventCount)
      (R : GeometricCutoffRecord (sliceHistoryR F s).toHistory i pp),
      (∀ b, linkedCanonicalWindow (R.static b)) →
      ∀ y ∈ frontier (range ((sliceHistoryR F s).toHistory.event i).oldOutput),
        ∃ (b : ((sliceHistoryR F s).toHistory.event i).RetainedBoundaryIndex)
          (c : StaticCap.neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 ∧
            (R.static b).inclusion ((R.static b).witness.retained c) = y

theorem frontierCollarSupply_of_full {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (h : FrontierCollarSupplyFull F q) : FrontierCollarSupply F q :=
  ⟨3 / 4, 0, by norm_num, fun s _ pp j R hd hn hf hr hacc hord hrad hlink =>
    h s pp hd hn hf hr hrad hacc hord j R hlink⟩

def StrongCanonicalSupply {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ρ : ℝ → ℝ) (ε C1 C2 : ℝ) : Prop :=
  ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
    ∀ x : s.stage.Carrier,
    ∀ hR : (ρ s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric ε C1 C2 x,
      W.capTubeHasNeckChart ε ∧
      ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
        ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
          (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
          IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
              (sub_le_self _ (inv_nonneg.mpr
                (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) ∧ S.metric s.time = s.metric.restrictOpen U ∧
          Nonempty (StrongNeck S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
              (sub_le_self _ (inv_nonneg.mpr
                (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) ε ⟨x, hxU⟩ s.time)

theorem strongCanonicalSupply_of_backwardTrace {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε C1 C2 : ℝ}
    (h : strongCanonicalSupply F ρ ε C1 C2) : StrongCanonicalSupply F ρ ε C1 C2 := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun s hs x hR => ?_⟩
  obtain ⟨W, hW, hneck⟩ := hT s hs x hR
  refine ⟨W, hW, fun nk hnk => ?_⟩
  obtain ⟨U, hxU, -, -, S, -, hS, -, hbase, hstrong⟩ := hneck nk hnk
  exact ⟨U, hxU, S, hS, hbase, hstrong⟩

theorem heps_of_coneEpsilon {ε : ℝ} (h : ConeEpsilonSupply ε) :
    13000 * (13000 * ε) ≤
      min (neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64) := by
  have h' : ε ≤ min (neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) /
      (13000 * 13000) := h
  rw [le_div_iff₀ (by norm_num)] at h'
  linarith

section Profile

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

def hasFrontierCollarFull (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  FrontierCollarSupplyFull F Hp.parameters

def StrongCanonical (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  StrongCanonicalSupply F Hp.parameters.neckRadius Hp.epsilon Hp.C1 Hp.C2

def CapWindowClause (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  ∀ (θ Dcap : ℝ), DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < Dcap → ∃ (Tc εc : ℝ), 0 < εc ∧
    ∀ s : RegularSlice F.observation, Tc ≤ s.time → ∀ T₀ : ℝ, Tc ≤ T₀ → T₀ ≤ s.time →
    ∀ (pp : CutoffParameters)
      (records : ∀ i : Fin (sliceHistoryR F s).eventCount,
        T₀ - θ ≤ (sliceHistoryR F s).time i.succ →
        GeometricCutoffRecord (sliceHistoryR F s).toHistory i pp),
      pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
      pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
      32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
      pp.modelAccuracy ≤ εc → 4 ≤ pp.modelOrder →
      (∀ i hi b, linkedCanonicalWindow ((records i hi).static b)) →
    ∀ (j : Fin (sliceHistoryR F s).eventCount)
      (hj : T₀ - θ ≤ (sliceHistoryR F s).time j.succ)
      (b : ((sliceHistoryR F s).toHistory.event j).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
      ∃ x : StaticCap.standardCapWindow pp.modelRadius, ‖x.val‖ < Dcap - 1 + 1 ∧
        ((records j hj).static b).window x =
          ((records j hj).static b).inclusion (((records j hj).static b).witness.cap z)

theorem capWindowClause (Hp : AnalyticSurgeryProfile F δ) : CapWindowClause Hp := by
  intro θ Dcap hD
  refine ⟨0, 1, one_pos, ?_⟩
  intro s _ T₀ _ _ pp records _ _ _ _ _ _ _ hlink j hj b z
  obtain ⟨-, -, -, -, -, -, -, h3, -, -⟩ := hlink j hj b
  obtain ⟨x, hx, hwin⟩ := h3 z
  exact ⟨x, by linarith, hwin⟩

def EnhancedFieldsFull (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0) : Prop :=
  linkedWindows Hp ∧ profileTimeDerivativeSupply Hp Ctime ∧ profileCollarWindowSupply Hp ∧ profileConeEpsilonSupply Hp ∧ profileLateLinkedRecordsSupply Hp ∧ profileLargerBallCanonicalLateSupply Hp ∧
    profileStrongCanonicalSupply Hp ∧ CompatibleUpgradedCapRecords Hp ∧
    hasModelConstraints Hp εProf.{u} ∧ hasFrontierCollarFull Hp

end Profile

structure EnhancedSurgeryProfileFull {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) extends EnhancedSurgeryProfile F δ where
  frontier_collar_full : hasFrontierCollarFull toAnalyticSurgeryProfile

def hasEnhancedAdmissibilityFull {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) : Prop :=
  Nonempty (EnhancedSurgeryProfileFull F δ)

section API

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem hasEnhancedAdmissibility_of_full (h : hasEnhancedAdmissibilityFull F δ) :
    hasEnhancedAdmissibility F δ :=
  let ⟨E⟩ := h
  ⟨E.toEnhancedSurgeryProfile⟩

theorem hasAnalyticAdmissibility_of_full (h : hasEnhancedAdmissibilityFull F δ) :
    hasAnalyticAdmissibility F δ :=
  hasAnalyticAdmissibility_of_enhanced (hasEnhancedAdmissibility_of_full h)

def EnhancedSurgeryProfileFull.ofFieldsFull (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0)
    (h : EnhancedFieldsFull Hp Ctime) : EnhancedSurgeryProfileFull F δ :=
  { toEnhancedSurgeryProfile := EnhancedSurgeryProfile.ofFields Hp Ctime
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
        frontierCollarSupply_of_full h.2.2.2.2.2.2.2.2.2⟩
    frontier_collar_full := h.2.2.2.2.2.2.2.2.2 }

theorem EnhancedSurgeryProfileFull.fieldsFull (E : EnhancedSurgeryProfileFull F δ) :
    EnhancedFieldsFull E.toAnalyticSurgeryProfile E.Ctime :=
  ⟨E.linked_windows, E.time_derivative, E.collar_window, E.epsilon_cone, E.late_linked_records,
    E.larger_ball_canonical, E.strong_canonical, E.compatible_cap_records, E.model_constraints,
    E.frontier_collar_full⟩

theorem hasEnhancedAdmissibilityFull_iff_exists_enhancedFieldsFull :
    hasEnhancedAdmissibilityFull F δ ↔
      ∃ (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0), EnhancedFieldsFull Hp Ctime :=
  ⟨fun ⟨E⟩ => ⟨E.toAnalyticSurgeryProfile, E.Ctime, E.fieldsFull⟩,
    fun ⟨Hp, Ctime, h⟩ => ⟨EnhancedSurgeryProfileFull.ofFieldsFull Hp Ctime h⟩⟩

theorem EnhancedSurgeryProfileFull.strong (E : EnhancedSurgeryProfileFull F δ) :
    StrongCanonical E.toAnalyticSurgeryProfile :=
  strongCanonicalSupply_of_backwardTrace E.strong_canonical

theorem EnhancedSurgeryProfileFull.heps (E : EnhancedSurgeryProfileFull F δ) :
    13000 * (13000 * E.toAnalyticSurgeryProfile.epsilon) ≤
      min (neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64) :=
  heps_of_coneEpsilon E.epsilon_cone

end API

def enhancedSurgeryFullExistence (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
    AntitoneOn δ (Ici 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
    hasEnhancedAdmissibilityFull F δ

def enhancedSurgeryFullExistenceStatement.{v} : Prop :=
  ∀ (P : ThreeManifold.EventData.OrientedThreeStage.{v}) (g : P.Metric), enhancedSurgeryFullExistence P g

theorem a12EnhancedConclusion_of_full {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (h : enhancedSurgeryFullExistence P g) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasEnhancedAdmissibility F δ :=
  let ⟨δ, F, ha, hd, hE⟩ := h
  ⟨δ, F, ha, hd, hasEnhancedAdmissibility_of_full hE⟩

end DifferentialGeometry.RicciFlow.LongTime
