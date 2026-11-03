module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CurvatureDriverResidualEventTimeNeckReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualEventTimeNeckFromRecentCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidualWithRefinedCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidual

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6Coarse)

theorem hgwResE4_of_engine {P : OrientedThreeStage.{u}} {g : P.Metric}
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
    (hpc : SurgeryParamCompat q 2)
    (hTr : ∀ n, recentThrN hrcs (fun m : ℕ => (m : ℝ) + 1) n ≤ T₀ n)
    (hΛ : ∀ n, lateLambdaThr q hδq ≤ T₀ n) :
    HgwResE4 F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ := by
  have hE4 : DrvResE4 F q records ε C1 C2 Ctime T₀ Qt a₀ :=
    extendedDriverResidualEstimate_of_eventTimeNeckSeparation hε hε' hC1 hC2' hCt hC2 hanti hder hrcs hδq hfine ha₀ hHI0 hT
    (extendedTimeDerivativeDriverResidualEstimateWithEventTimeNeckSeparation_of_recentCutoffSupply (Qt := Qt) hanti hrcs hδq hTr hΛ)
  exact ⟨hpc, hDrvJ_of_drvRes3 hε hεX hεN hεle hC2 hanti hder hfresh records hfine ha₀
      hHI0 hT₀δ (driver_residual_of_core hE4),
    hDext_of_drvRes3 hε hεX hεN hεle hC2 hanti hder hfresh records hfine ha₀ hHI0 hT₀δ
      (driver_residual_of_core hE4)⟩

theorem localGapDepthExtensionResidualAtEightRadiusWithRefinedCeiling_of_recentCutoffSupply {P : OrientedThreeStage.{u}} {g : P.Metric}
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
    (hpc : SurgeryParamCompat q 2)
    (hTr : ∀ n, recentThrN hrcs (fun m : ℕ => (m : ℝ) + 1) n ≤ T₀ n)
    (hΛ : ∀ n, lateLambdaThr q hδq ≤ T₀ n) :
    localGapDepthExtensionResidualAtEightRadiusWithRefinedCeiling F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ := by
  have hE4 : truncatedDriverResidualWithScalarLowerBoundAndRescaledHighScalarCapWindow F q records 8 ε C1 C2 Ctime (LongTime.p6FineEta ε)
      (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε)) (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε))
      (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε)).toNNReal T₀ Qt a₀ :=
    timeDerivativeDriverResidualEstimateWithCurvatureLowerBound_of_eventTimeNeckSeparation hη hη' hC1 hC1 hCt hC2 hanti hder hrcs hδq hfine ha₀ hHI0 hT
    (extendedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndEventTimeNeckSeparation_of_recentCutoffSupply (Qt := Qt) hanti hrcs hδq hTr hΛ)
  exact ⟨hpc, exists_cutoff_records_and_depth_extendable_of_truncated_driver_residual_without_terminal_slab (Cg := 8) (by norm_num) hε hεX hεN hεle hC2 hanti hder
      hfresh records hfine ha₀ hHI0 hT₀δ (refinedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBound_of_extendedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBound hE4),
    depth_extendable_of_truncated_driver_residual_without_terminal_slab (Cg := 8) (by norm_num) hε hεX hεN hεle hC2 hanti hder
      hfresh records hfine ha₀ hHI0 hT₀δ (refinedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBound_of_extendedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBound hE4)⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
