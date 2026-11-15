module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedCoreCeilingBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CurvatureDriverResidualEventTimeNeckReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapDerivativeResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverCoreResidual

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6Coarse)

def driverResidualWithEventTimeNeckSeparation
    {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : CutoffParameters) (ε C1 C2 : ℝ)
    (Ctime _Ctime₀ : ℝ≥0) (T₀ Qt : ℕ → ℝ)
    (_Cb _Rn _ζ _δ₀ : ℝ≥0 → ℕ → ℝ) (_m₀ : ℝ≥0 → ℕ → ℕ) (a₀ : ℝ) : Prop :=
  (SurgeryParamCompat q 2) ∧
  ∀ records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q,
    (∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale) →
    0 < a₀ → (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
    (∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1)) →
    extendedTimeDerivativeDriverResidualEstimateWithEventTimeNeckSeparation F q records ε C1 C2 Ctime T₀ Qt

def eightRadiusDriverResidualWithEventTimeNeckSeparation
    {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : CutoffParameters) (ε C1 C2 : ℝ)
    (Ctime _Ctime₀ : ℝ≥0) (T₀ Qt : ℕ → ℝ)
    (_Cb _Rn _ζ _δ₀ : ℝ≥0 → ℕ → ℝ) (_m₀ : ℝ≥0 → ℕ → ℕ) (a₀ : ℝ) : Prop :=
  (SurgeryParamCompat q 2) ∧
  ∀ records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q,
    (∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale) →
    0 < a₀ → (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
    (∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1)) →
    extendedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndEventTimeNeckSeparation F q records 8 ε C1 C2 Ctime (LongTime.p6FineEta ε)
      (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε)) (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε))
      (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε)).toNNReal T₀ Qt

theorem theta_bound_of_cutoff_residual_estimate {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ} {a₀ : ℝ}
    (h : ObservedHistory.driverResidualFromSpatialWitnessCeiling F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀) :
    driverResidualWithEventTimeNeckSeparation F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ :=
  ⟨h.1, fun records hfine ha₀ hHI hδ => timeDerivativeDriverResidualEstimateWithEventTimeNeckSeparation_of_timeDerivativeDriverResidualEstimate (h.2 records hfine ha₀ hHI hδ)⟩

theorem theta_bound_of_fine_cutoff_residual_estimate {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ} {a₀ : ℝ}
    (h : driverCoreResidualWithCanonicalWitnessCeiling F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀) :
    eightRadiusDriverResidualWithEventTimeNeckSeparation F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ :=
  ⟨h.1, fun records hfine ha₀ hHI hδ => timeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndEventTimeNeckSeparation_of_timeDerivativeDriverResidualEstimateWithCurvatureLowerBound (h.2 records hfine ha₀ hHI hδ)⟩

theorem theta_bound_of_driver_residual {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {T₀ Qt : ℕ → ℝ} (h : driverResidualWithTimeDerivative F q records ε C1 C2 Ctime T₀ Qt) :
    extendedTimeDerivativeDriverResidualEstimateWithEventTimeNeckSeparation F q records ε C1 C2 Ctime T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, θ₀, hθ₀, hθ⟩ :=
    h A hA ind Tno pTo r hr hk h2r hsmo hvolo aSeed haT hclock h1 hsm hlate
      seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
      hball hdistσ hev hlt
  exact ⟨θ₀, hθ₀, hθ⟩

theorem theta_bound_of_uniform_cutoff_residual_estimate {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ} {a₀ : ℝ}
    (h : localGapDerivativeResidual F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀) :
    driverResidualWithEventTimeNeckSeparation F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ :=
  ⟨h.1, fun records hfine _ _ _ => theta_bound_of_driver_residual (h.2 records hfine)⟩

theorem csSeq_le_C1_ceiling (Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) {C1 : ℝ}
    (h : DifferentialGeometry.RicciFlow.LongTime.firstClosedTermCeiling.{u} DifferentialGeometry.RicciFlow.LongTime.retainedFirstParameter.{u} Γ ≤ C1) :
    DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} Γ.epsilon ≤ C1 :=
  ((DifferentialGeometry.RicciFlow.LongTime.sequenceRateDriverResidualUniformCoefficientBound_le_joint_bound.{u} _).trans
    (DifferentialGeometry.RicciFlow.LongTime.hnR_dominated.{u} Γ).1).trans h

theorem csSeq_le_C2_ceiling (Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) {C2 : ℝ}
    (h : DifferentialGeometry.RicciFlow.LongTime.secondClosedTermCeiling.{u} DifferentialGeometry.RicciFlow.LongTime.retainedSecondParameter.{u} Γ ≤ C2) :
    DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} Γ.epsilon ≤ C2 :=
  ((DifferentialGeometry.RicciFlow.LongTime.sequenceRateDriverResidualUniformCoefficientBound_le_joint_bound.{u} _).trans
    (DifferentialGeometry.RicciFlow.LongTime.hnR_dominated.{u} Γ).2.1).trans h

theorem ctSeq_le_Ctime_ceiling (Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) {Ctime : ℝ≥0}
    (h : DifferentialGeometry.RicciFlow.LongTime.retainedTimeCeiling.{u} Γ ≤ Ctime) :
    DifferentialGeometry.RicciFlow.LongTime.ctSeq.{u} Γ.epsilon ≤ Ctime :=
  ((DifferentialGeometry.RicciFlow.LongTime.sequenceRateDriverResidualUniformTimeBound_le_joint_bound.{u} _).trans
    (DifferentialGeometry.RicciFlow.LongTime.hnR_dominated.{u} Γ).2.2).trans h

theorem csSeq_le_fine_ceiling (Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) :
    DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} (LongTime.p6FineEta Γ.epsilon) ≤
      LongTime.p6Coarse.{u} (LongTime.p6FineEta Γ.epsilon) :=
  (DifferentialGeometry.RicciFlow.LongTime.sequenceRateDriverResidualUniformCoefficientBound_le_joint_bound.{u} _).trans
    (DifferentialGeometry.RicciFlow.LongTime.hnR_dominated_fine.{u} Γ).1

theorem ctSeq_le_fine_ceiling (Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) :
    DifferentialGeometry.RicciFlow.LongTime.ctSeq.{u} (LongTime.p6FineEta Γ.epsilon) ≤
      (LongTime.p6Coarse.{u} (LongTime.p6FineEta Γ.epsilon)).toNNReal :=
  (DifferentialGeometry.RicciFlow.LongTime.sequenceRateDriverResidualUniformTimeBound_le_joint_bound.{u} _).trans
    (DifferentialGeometry.RicciFlow.LongTime.hnR_dominated_fine.{u} Γ).2

theorem driverResidualAndDepthExtension_of_eventTimeNeckResidual {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ} {a₀ : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 11) (hεX : ε ≤ crossingWindowNeckAccuracy.{u})
    (hεN : ε ≤ crossingNeckAccuracy.{u}) (hεle : ε ≤ coneAccuracy)
    (hC1 : DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} ε ≤ C1) (hC2' : DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} ε ≤ C2)
    (hCt : DifferentialGeometry.RicciFlow.LongTime.ctSeq.{u} ε ≤ Ctime) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory)
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (hfine :
      ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (ha₀ : 0 < a₀)
    (hHI0 : ∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hT₀δ : ∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1))
    (hT : ∀ n, thetaJ.{u} records hrcs hanti hδq hfine ha₀ hHI0 hε hε' Ctime n ≤ T₀ n)
    (h : driverResidualWithEventTimeNeckSeparation F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀) :
    HgwResE4 F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ := by
  have hE4 := extendedDriverResidualEstimate_of_eventTimeNeckSeparation hε hε' hC1 hC2' hCt hC2 hanti hder hrcs hδq hfine ha₀ hHI0 hT
    (h.2 records hfine ha₀ hHI0 hT₀δ)
  exact ⟨h.1, hDrvJ_of_drvRes3 hε hεX hεN hεle hC2 hanti hder hfresh records hfine ha₀
      hHI0 hT₀δ (driver_residual_of_core hE4),
    hDext_of_drvRes3 hε hεX hεN hεle hC2 hanti hder hfresh records hfine ha₀ hHI0 hT₀δ
      (driver_residual_of_core hE4)⟩

theorem localGapDepthExtensionResidualAtEightRadiusWithRefinedCeiling_of_eventTimeNeckResidual {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ} {a₀ : ℝ}
    (hε : 0 < ε) (hεX : ε ≤ crossingWindowNeckAccuracy.{u}) (hεN : ε ≤ crossingNeckAccuracy.{u})
    (hεle : ε ≤ coneAccuracy)
    (hη : 0 < LongTime.p6FineEta ε) (hη' : LongTime.p6FineEta ε < 1 / 11)
    (hC1 : DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} (LongTime.p6FineEta ε) ≤
      LongTime.p6Coarse.{u} (LongTime.p6FineEta ε))
    (hCt : DifferentialGeometry.RicciFlow.LongTime.ctSeq.{u} (LongTime.p6FineEta ε) ≤
      (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε)).toNNReal) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory)
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (hfine :
      ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (ha₀ : 0 < a₀)
    (hHI0 : ∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hT₀δ : ∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1))
    (hT : ∀ n, thetaJ.{u} records hrcs hanti hδq hfine ha₀ hHI0 hη hη' Ctime n ≤ T₀ n)
    (h : eightRadiusDriverResidualWithEventTimeNeckSeparation F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀) :
    localGapDepthExtensionResidualAtEightRadiusWithRefinedCeiling F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ := by
  have hE4 : truncatedDriverResidualWithScalarLowerBoundAndRescaledHighScalarCapWindow F q records 8 ε C1 C2 Ctime (LongTime.p6FineEta ε)
      (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε)) (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε))
      (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε)).toNNReal T₀ Qt a₀ :=
    timeDerivativeDriverResidualEstimateWithCurvatureLowerBound_of_eventTimeNeckSeparation hη hη' hC1 hC1 hCt hC2 hanti hder hrcs hδq hfine ha₀ hHI0 hT
      (h.2 records hfine ha₀ hHI0 hT₀δ)
  have hE3 := refinedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBound_of_extendedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBound hE4
  have hCg8 : (4 : ℝ) ≤ 8 := by norm_num
  have hDrvJ := exists_cutoff_records_and_depth_extendable_of_truncated_driver_residual_without_terminal_slab (Cg := 8) hCg8 hε hεX hεN hεle hC2 hanti hder
    hfresh records hfine ha₀ hHI0 hT₀δ hE3
  have hDext := depth_extendable_of_truncated_driver_residual_without_terminal_slab (Cg := 8) hCg8 hε hεX hεN hεle hC2 hanti hder
    hfresh records hfine ha₀ hHI0 hT₀δ hE3
  exact ⟨h.1, hDrvJ, hDext⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
