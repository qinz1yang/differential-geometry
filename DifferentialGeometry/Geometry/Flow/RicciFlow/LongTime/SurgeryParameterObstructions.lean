module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidualWithSpatialWitnessCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapDerivativeResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedEventWindowDriverResidualRates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParameterCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SelectorCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidualCounterexamples

@[expose] public section

section DriverResidualDepthExtendability

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

def driverResidualAtHorizonWithCanonicalWindowSupply
    {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : CutoffParameters) (ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) : Prop :=
  (SurgeryParamCompat q 2) ∧
  ∀ records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q,
    (∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale) →
    driverResidualAtHorizon F q records ε C1 C2 Ctime T₀ Qt

theorem driver_and_depth_residual_of_driver_residual_without_derivative_bound {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ} {a₀ : ℝ}
    (hε : 0 < ε) (hεX : ε ≤ crossingWindowNeckAccuracy.{u}) (hεN : ε ≤ crossingNeckAccuracy.{u})
    (hεle : ε ≤ coneAccuracy) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory)
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hfine :
      ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (h : driverResidualAtHorizonWithCanonicalWindowSupply F q ε C1 C2 Ctime T₀ Qt) :
    HgwResE4 F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ :=
  ⟨h.1, exists_cutoffRecords_and_forall_subseq_depthExtendable_of_driverResidualAtHorizon hε hεX hεN hεle hC2 hanti hder hfresh records hfine (h.2 records hfine),
    forall_subseq_depthExtendable_of_driverResidualAtHorizon hε hεX hεN hεle hC2 hanti hder hfresh records hfine (h.2 records hfine)⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end DriverResidualDepthExtendability

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section
universe u
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
open Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling extendedFirstCeilingTerm extendedSecondCeilingTerm extendedTimeCeiling badSpatialWitnessCeiling badTransitionMargin)

namespace ObservedHistory
open DifferentialGeometry.RicciFlow.Surgery (PreparedSpatialChain)

def stepRho : ℝ → ℝ := fun t => if t < 1 then 1 else 1 / 4

def halfDelta : ℝ → ℝ := fun _ => 1 / 2

theorem halfDelta_pos : ∀ t, 0 < halfDelta t := fun _ => by
  unfold halfDelta; norm_num

theorem halfDelta_lt_one : ∀ t, halfDelta t < 1 := fun _ => by
  unfold halfDelta; norm_num

theorem stepRho_pos : ∀ t, 0 < stepRho t := fun t => by
  unfold stepRho; split_ifs <;> norm_num

theorem not_paramCompat_step (p₀ : CutoffParameters) :
    ¬ SurgeryParamCompat (withRadii p₀ halfDelta stepRho halfDelta_pos
      halfDelta_lt_one stepRho_pos) 2 := by
  rintro ⟨-, h⟩
  have h0 := h (9 / 10) 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num [withRadii, halfDelta, stepRho] at h0

theorem paramCompat_const (p₀ : CutoffParameters) :
    SurgeryParamCompat (withRadii p₀ halfDelta (fun _ => 1) halfDelta_pos
      halfDelta_lt_one (fun _ => one_pos)) 2 :=
  paramCompat_of_const _ 2 (fun _ _ => rfl)

theorem hpc_of_hcap {P : OrientedThreeStage.{u}} {g : P.Metric} {pB : CutoffParameters}
    {Γf : ClosedBirthConstants} {Cdist : ℝ≥0} {εR : ℝ}
    {T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εR} {q : CutoffParameters}
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t)
    (hcap : ∀ j, (T.request j).accuracyCap * (T.block j).radius ≤ (T.lookahead j).rNext) :
    SurgeryParamCompat q 2 :=
  paramCompat_q_of_requestCap hq hcap

theorem not_E4_of_not_pc {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ}
    {a₀ : ℝ} (hbad : ¬ SurgeryParamCompat q 2) :
    ¬ HgwResE4 F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ :=
  fun h => hbad h.1

theorem not_driverResidualAtHorizonWithFineRecords_of_not_surgeryParamCompat {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ} (hbad : ¬ SurgeryParamCompat q 2) :
    ¬ driverResidualAtHorizonWithCanonicalWindowSupply F q ε C1 C2 Ctime T₀ Qt :=
  fun h => hbad h.1

theorem not_localGapDerivativeResidual_of_not_surgeryParamCompat {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ}
    {a₀ : ℝ} (hbad : ¬ SurgeryParamCompat q 2) :
    ¬ localGapDerivativeResidual F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ :=
  fun h => hbad h.1

theorem not_localGapResidualAtEightRadiusWithSelectedCutoffs_of_not_surgeryParamCompat {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ} (hbad : ¬ SurgeryParamCompat q 2) :
    ¬ localGapResidualAtEightRadiusWithSelectedCutoffs F q ε C1 C2 Ctime T₀ Qt :=
  fun h => hbad h.1

theorem not_localGapDepthExtensionResidualAtEightRadiusWithSpatialWitnessCeiling_of_not_surgeryParamCompat {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ} (hbad : ¬ SurgeryParamCompat q 2) :
    ¬ localGapDepthExtensionResidualAtEightRadiusWithSpatialWitnessCeiling F q ε C1 C2 Ctime T₀ Qt :=
  fun h => hbad h.1

instance instIsManifoldStageZeroCarrier_VAC
    {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ) :
    IsManifold ThreeModel 1 ((F.tower.history n).stage 0).Carrier :=
  by infer_instance

theorem false_of_uniform_cutoff_derivative_residual_and_not_surgeryParamCompat (P : OrientedThreeStage.{u}) (g : P.Metric)
    (_hresJ :
      ∀ (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ),
      (∀ (C : ℝ≥0) (n : ℕ), 0 < Cb C n ∧ Cb C n ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < ζ C n ∧ ζ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < δ₀ C n ∧ δ₀ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), (n : ℝ) + 1 ≤ Rn C n) → (∀ (C : ℝ≥0) (n : ℕ), n + 2 ≤ m₀ C n) →
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εSel.{u} Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = LongTime.firstClosedTermCeiling.{u} LongTime.extendedFirstCeilingTerm.{u} Γ →
      C2 = LongTime.secondClosedTermCeiling.{u} LongTime.extendedSecondCeilingTerm.{u} Γ →
      Ctime = LongTime.extendedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      localGapDerivativeResidual F q ε C1 C2 Ctime Ctime₀ T₀ (fun _ => (0 : ℝ)) Cb Rn ζ δ₀ m₀ a₀)
    {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants} (hfine : LongTime.FineOf.{u} Γf Γ)
    (he1 : Γ.epsilon ≤ εStrong.{u}) (he2 : Γ.epsilon ≤ LongTime.epsW.{u})
    (Cdist : ℝ≥0) (εR : ℝ)
    (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εR)
    (hbud : ∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
      (T.block j) (T.lookahead j) (T.request j))
    (hS : LongTime.SameConstructionRetentionSupplyPlus T)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hFT : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t)
    (hacc : pB.modelAccuracy ≤ εSel.{u} Γ Γf)
    (hrad : LongTime.capWindowRadius + 1 ≤ pB.modelRadius)
    (hord : 2 ≤ pB.modelOrder) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hbad : ¬ SurgeryParamCompat (LongTime.chainDiagonal T.toChain) 2) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := cexTuple_premises
  obtain ⟨Θ, hΘ⟩ := _hresJ cexCb cexRn cexDelta cexDelta counterexampleModelOrder h1 h2 h2 h3 h4
    hfine he1 he2 Cdist εR T hbud hS F q hFT hq hacc hrad hord ha₀ hHI
  have hpc := (hΘ (T₀ := Θ) rfl rfl rfl rfl rfl (fun _ => le_rfl)).1
  exact hbad (paramCompat_of_eqOn hpc fun t ht => ⟨(hq t ht).1.symm, (hq t ht).2.symm⟩)

theorem false_of_uniform_depth_extendability_residual_and_not_surgeryParamCompat (P : OrientedThreeStage.{u}) (g : P.Metric)
    (_hresJ8 :
      ∀ (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ),
      (∀ (C : ℝ≥0) (n : ℕ), 0 < Cb C n ∧ Cb C n ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < ζ C n ∧ ζ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < δ₀ C n ∧ δ₀ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), (n : ℝ) + 1 ≤ Rn C n) → (∀ (C : ℝ≥0) (n : ℕ), n + 2 ≤ m₀ C n) →
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εSel.{u} Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = LongTime.firstClosedTermCeiling.{u} LongTime.extendedFirstCeilingTerm.{u} Γ →
      C2 = LongTime.secondClosedTermCeiling.{u} LongTime.extendedSecondCeilingTerm.{u} Γ →
      Ctime = LongTime.extendedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      localGapDepthExtensionResidualAtEightRadiusWithSpatialWitnessCeiling F q ε C1 C2 Ctime T₀ (fun _ => (0 : ℝ)))
    {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants} (hfine : LongTime.FineOf.{u} Γf Γ)
    (he1 : Γ.epsilon ≤ εStrong.{u}) (he2 : Γ.epsilon ≤ LongTime.epsW.{u})
    (Cdist : ℝ≥0) (εR : ℝ)
    (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εR)
    (hbud : ∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
      (T.block j) (T.lookahead j) (T.request j))
    (hS : LongTime.SameConstructionRetentionSupplyPlus T)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hFT : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t)
    (hacc : pB.modelAccuracy ≤ εSel.{u} Γ Γf)
    (hrad : LongTime.capWindowRadius + 1 ≤ pB.modelRadius)
    (hord : 2 ≤ pB.modelOrder) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hbad : ¬ SurgeryParamCompat (LongTime.chainDiagonal T.toChain) 2) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := cexTuple_premises
  obtain ⟨Θ, hΘ⟩ := _hresJ8 cexCb cexRn cexDelta cexDelta counterexampleModelOrder h1 h2 h2 h3 h4
    hfine he1 he2 Cdist εR T hbud hS F q hFT hq hacc hrad hord ha₀ hHI
  have hpc := (hΘ (T₀ := Θ) rfl rfl rfl rfl rfl (fun _ => le_rfl)).1
  exact hbad (paramCompat_of_eqOn hpc fun t ht => ⟨(hq t ht).1.symm, (hq t ht).2.symm⟩)

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
