module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalCutoffConfigurationDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalWindowSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffRecordCapWindowAvoidance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventKappaLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GuardedFreshFootprint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.JointPrefixCoarseConstantsClosedTargetNoncollapsed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateRecordScaleSeparation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalKappaFromDriver
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterTwoLevelTimeEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParameterCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RecentCutoffNeckScaleBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RestrictedRecordKappaLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SelectorCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallDeltaRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StandardCapWindowWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StandardCenterSelectionCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualEventTimeNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualEventTimeNeckDefinitions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThresholdSeedDriverResidualSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThetaTail
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncanonicalAlternative

public section

section


set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (DepthExtendable)

theorem extendedTimeDerivativeDriverResidualEstimateWithEventTimeNeckSeparation_of_recentCutoffSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {T₀ Qt : ℕ → ℝ} (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (hTr : ∀ n, recentThrN hrcs (fun m : ℕ => (m : ℝ) + 1) n ≤ T₀ n)
    (hΛ : ∀ n, lateLambdaThr q hδq ≤ T₀ n) :
    extendedTimeDerivativeDriverResidualEstimateWithEventTimeNeckSeparation F q records ε C1 C2 Ctime T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  refine ⟨1, one_pos, ?_⟩
  intro j hjt htj B hB
  refine Filter.Eventually.of_forall ?_
  intro n i hi b _ _
  have hTno : ∀ k, (Tno k : ℝ) = c k * (Tn k : ℝ) := fun k => by
    have : (Tn k : ℝ) = (Tno k : ℝ) / c k := rfl
    rw [this]; field_simp [(hc k).ne']
  have hTno0 : ∀ k, 0 ≤ (Tno k : ℝ) := fun k => (Tno k).2.1
  have h2c : ∀ k, 2 * c k < (Tno k : ℝ) := fun k => h2r k
  have hρK : ∀ k, ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹ =
      c k * (q.neckRadius (Tno k : ℝ) ^ 2)⁻¹ := fun k => by
    rw [hTno k]; exact Surgery.Topology.RetainedCoreHistory.neckRadius_rescale_inv_sq (hc k) q (Tn k : ℝ)
  have hcn := hc n
  have hR' : R n ≤ c n * (q.neckRadius (Tno n : ℝ) ^ 2)⁻¹ := by
    rw [← hρK n]; exact hRρ n
  have habs : ((n : ℝ) + 1) / c n ≤ (q.neckRadius (Tno n : ℝ) ^ 2)⁻¹ := by
    rw [div_le_iff₀ hcn, mul_comm]
    exact (hRr n).trans hR'
  have hhi : max 1 (c n * (aSeed n : ℝ) / c n) ≤
      ((F.tower.history (ind n)).rescale (c n) (hc n)).time i.succ := by
    rw [DifferentialGeometry.Analysis.Estimates.max_one_mul_div_cancel hcn (h1 n)]
    have := hclock n
    linarith
  have key := (F.tower.history (ind n)).hscaleK_rescale (hc n)
    (fun i' _ => records (ind n) i') (T₀ := c n * (aSeed n : ℝ))
    (A := (n : ℝ) + 1) (B := (n : ℝ) + 1) (Q := (q.neckRadius (Tno n : ℝ) ^ 2)⁻¹)
    (fun i' hi' b' => by
      rw [max_eq_right habs]
      have hb := birthN_aSeed records hrcs hanti hδq ind (fun m : ℕ => (m : ℝ) + 1)
        (T₀ := T₀) (c := c) (aS := fun k => (aSeed k : ℝ)) (Tn := fun k => (Tn k : ℝ))
        (Tno := fun k => (Tno k : ℝ)) hTr hΛ hlate hc hTno hTno0 h2c hclock n i' hi' b'
      simpa only [max_self] using hb) i hhi b
  rw [hρK n]
  exact key

theorem extendedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndEventTimeNeckSeparation_of_recentCutoffSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q} {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (hTr : ∀ n, recentThrN hrcs (fun m : ℕ => (m : ℝ) + 1) n ≤ T₀ n)
    (hΛ : ∀ n, lateLambdaThr q hδq ≤ T₀ n) :
    extendedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndEventTimeNeckSeparation F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  refine ⟨1, one_pos, ?_⟩
  intro j hjt htj B hB
  refine Filter.Eventually.of_forall ?_
  intro n i hi b _ _
  have hTno : ∀ k, (Tno k : ℝ) = c k * (Tn k : ℝ) := fun k => by
    have : (Tn k : ℝ) = (Tno k : ℝ) / c k := rfl
    rw [this]; field_simp [(hc k).ne']
  have hTno0 : ∀ k, 0 ≤ (Tno k : ℝ) := fun k => (Tno k).2.1
  have h2c : ∀ k, 2 * c k < (Tno k : ℝ) := fun k => h2r k
  have hρK : ∀ k, ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹ =
      c k * (q.neckRadius (Tno k : ℝ) ^ 2)⁻¹ := fun k => by
    rw [hTno k]; exact Surgery.Topology.RetainedCoreHistory.neckRadius_rescale_inv_sq (hc k) q (Tn k : ℝ)
  have hcn := hc n
  have hR' : R n ≤ c n * (q.neckRadius (Tno n : ℝ) ^ 2)⁻¹ := by
    rw [← hρK n]; exact hRρ n
  have habs : ((n : ℝ) + 1) / c n ≤ (q.neckRadius (Tno n : ℝ) ^ 2)⁻¹ := by
    rw [div_le_iff₀ hcn, mul_comm]
    exact (hRr n).trans hR'
  have hhi : max 1 (c n * (aSeed n : ℝ) / c n) ≤
      ((F.tower.history (ind n)).rescale (c n) (hc n)).time i.succ := by
    rw [DifferentialGeometry.Analysis.Estimates.max_one_mul_div_cancel hcn (h1 n)]
    have := hclock n
    linarith
  have key := (F.tower.history (ind n)).hscaleK_rescale (hc n)
    (fun i' _ => records (ind n) i') (T₀ := c n * (aSeed n : ℝ))
    (A := (n : ℝ) + 1) (B := (n : ℝ) + 1) (Q := (q.neckRadius (Tno n : ℝ) ^ 2)⁻¹)
    (fun i' hi' b' => by
      rw [max_eq_right habs]
      have hb := birthN_aSeed records hrcs hanti hδq ind (fun m : ℕ => (m : ℝ) + 1)
        (T₀ := T₀) (c := c) (aS := fun k => (aSeed k : ℝ)) (Tn := fun k => (Tn k : ℝ))
        (Tno := fun k => (Tno k : ℝ)) hTr hΛ hlate hc hTno hTno0 h2c hclock n i' hi' b'
      simpa only [max_self] using hb) i hhi b
  rw [hρK n]
  exact key

end DifferentialGeometry.RicciFlow.LongTime
end
end

section


noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6Coarse)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hgwResE4_of_engine {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ} {a₀ : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 11) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u})
    (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u}) (hεle : ε ≤ Surgery.Topology.coneAccuracy)
    (hC1 : DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} ε ≤ C1) (hC2' : DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} ε ≤ C2)
    (hCt : DifferentialGeometry.RicciFlow.LongTime.ctSeq.{u} ε ≤ Ctime) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory)
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (hfine :
      ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (ha₀ : 0 < a₀)
    (hHI0 : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hT₀δ : ∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1))
    (hT : ∀ n, thetaJ.{u} records hrcs hanti hδq hfine ha₀ hHI0 hε hε' Ctime n ≤ T₀ n)
    (hpc : SurgeryParamCompat q 2)
    (hTr : ∀ n, recentThrN hrcs (fun m : ℕ => (m : ℝ) + 1) n ≤ T₀ n)
    (hΛ : ∀ n, lateLambdaThr q hδq ≤ T₀ n) :
    EventData.ObservedHistory.HgwResE4 F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ := by
  have hE4 : DrvResE4 F q records ε C1 C2 Ctime T₀ Qt a₀ :=
    extendedDriverResidualEstimate_of_eventTimeNeckSeparation hε hε' hC1 hC2' hCt hC2 hanti hder hrcs hδq hfine ha₀ hHI0 hT
    (extendedTimeDerivativeDriverResidualEstimateWithEventTimeNeckSeparation_of_recentCutoffSupply (Qt := Qt) hanti hrcs hδq hTr hΛ)
  exact ⟨hpc, hDrvJ_of_drvRes3 hε hεX hεN hεle hC2 hanti hder hfresh records hfine ha₀
      hHI0 hT₀δ (driver_residual_of_core hE4),
    hDext_of_drvRes3 hε hεX hεN hεle hC2 hanti hder hfresh records hfine ha₀ hHI0 hT₀δ
      (driver_residual_of_core hE4)⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.localGapDepthExtensionResidualAtEightRadiusWithRefinedCeiling_of_recentCutoffSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ} {a₀ : ℝ}
    (hε : 0 < ε) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u}) (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u})
    (hεle : ε ≤ Surgery.Topology.coneAccuracy)
    (hη : 0 < LongTime.p6FineEta ε) (hη' : LongTime.p6FineEta ε < 1 / 11)
    (hC1 : DifferentialGeometry.RicciFlow.LongTime.csSeq.{u} (LongTime.p6FineEta ε) ≤
      LongTime.p6Coarse.{u} (LongTime.p6FineEta ε))
    (hCt : DifferentialGeometry.RicciFlow.LongTime.ctSeq.{u} (LongTime.p6FineEta ε) ≤
      (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε)).toNNReal) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory)
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (hfine :
      ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (ha₀ : 0 < a₀)
    (hHI0 : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hT₀δ : ∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1))
    (hT : ∀ n, thetaJ.{u} records hrcs hanti hδq hfine ha₀ hHI0 hη hη' Ctime n ≤ T₀ n)
    (hpc : SurgeryParamCompat q 2)
    (hTr : ∀ n, recentThrN hrcs (fun m : ℕ => (m : ℝ) + 1) n ≤ T₀ n)
    (hΛ : ∀ n, lateLambdaThr q hδq ≤ T₀ n) :
    EventData.ObservedHistory.localGapDepthExtensionResidualAtEightRadiusWithRefinedCeiling F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ := by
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

end DifferentialGeometry.RicciFlow.LongTime
end
end


set_option autoImplicit false

noncomputable section
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling retainedFirstParameter retainedSecondParameter retainedTimeCeiling p6Bad retainedTransitionMargin)

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime (p6Coarse one_le_p6Coarse p6CoarseC_le_p6Coarse)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.canonicalLateTimeCore_of_late_linked_records
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ)
    (hεP6 : ∀ Γ Γf, 0 < εP6 Γ Γf)
    (Cgsel : ClosedBirthConstants → ClosedBirthConstants → ℝ)
    (hCg4 : ∀ Γ Γf, 4 ≤ Cgsel Γ Γf)
    (hinit :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ n, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x,
        Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
          -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hrecT :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ n, ∃ pF : Surgery.Topology.CutoffParameters,
        Nonempty (∀ i, Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i pF))
    (hdistLA :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      DifferentialGeometry.RicciFlow.LongTime.collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos →
      ∀ {ε C1 C2 : ℝ} {Ctime : ℝ≥0}, ε = Γ.epsilon →
      C1 = firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ →
      C2 = secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ →
      Ctime = retainedTimeCeiling.{u} Γ →
      ∀ Aseed : ℝ, 1 < Aseed →
        ∀ (T r : ℝ), 0 < T → 0 < r →
        ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
          let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
            ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
          ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
            (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
          ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
            (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
            (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
            (∀ k, ENNReal.ofReal (Aseed⁻¹ * 1 ^ 3) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh k).stageAt (Tn k)).Carrier
                ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k))
                (riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k))
                  (pT k) 1)) →
            (∀ k, 2 < (Tn k : ℝ)) →
            (∀ k (w : ℝ), (Tn k : ℝ) - 1 ^ 2 / 2 ≤ w → w ≤ (Tn k : ℝ) →
              q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k) ≤ 1) →
          ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
              ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
            (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
            (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
            (∀ k, R k =
              metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
            (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
            Tendsto L atTop atTop →
            (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
            (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
              (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
              ∀ z : ((Kh k).stageAt v).Carrier,
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                    ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                      ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                  riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                      ((seedTrace k).point ((Kh k).activeStage (σ k))
                        ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                    ENNReal.ofReal (L k / Real.sqrt (R k)) →
                4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
                (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
            (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
            (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
            Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
            Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
            (∀ᶠ k in atTop,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                  ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                    ((Kh k).activeStage_mono (hsT k))) (y k) +
                ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((Aseed + 3) * 1)) →
            (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
          ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
          ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
            (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
            ((Kh k).event (i k)).RegularCrossing p' q →
            ∀ (h1 : (Kh k).activeStage (aSeed k) ≤ (i k).castSucc)
              (h2 : (i k).castSucc ≤ (Kh k).activeStage (Tn k)),
            ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ, ∀ τ : ℝ,
              t - T / R k ≤ τ → τ ≤ t → (Kh k).time (i k).castSucc < τ →
              ∀ z ∈ riemannianBallOf (((Kh k).event (i k)).incoming.flow.metric t) p'
                  (r / Real.sqrt (R k)),
                riemannianEDistOf (((Kh k).event (i k)).incoming.flow.metric τ)
                    ((seedTrace k).point (i k).castSucc h1 h2) z ≤
                  riemannianEDistOf (((Kh k).event (i k)).incoming.flow.metric t)
                    ((seedTrace k).point (i k).castSucc h1 h2) z + ENNReal.ofReal 1) :
  ∃ εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ,
    (∀ Γ Γf, 0 < εP6 Γ Γf) ∧
    ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
    Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} → ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
      (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
    (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j (T.block j) (T.lookahead j)
      (T.request j)) →
    SameConstructionRetentionSupplyPlus T →
    ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
    (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
    DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q →
    (∀ j : ℕ, (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤
        (T.lookahead j).rNext) →
    pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
    2 ≤ pB.modelOrder → collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos →
    CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ)
      (secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ) (retainedTimeCeiling.{u} Γ) := by
  have hmargin := @EventData.ObservedHistory.regularCrossing_seed_trace_edist_le_add_with_witness_ceiling P g εP6
  have hrecords := @EventData.ObservedHistory.eventually_exists_cutoff_records_with_capWindowAvoidance_nearCrossing P g εP6
  have hderivL := @EventData.ObservedHistory.scalar_derivative_le_of_sameConstructionRetentionSupply P g εP6 Cgsel hCg4
  have hgradL := @EventData.ObservedHistory.scalarDifferential_le_of_sameConstructionRetentionSupply P g εP6 Cgsel hCg4
  have hscaleSep := @eventually_exists_scale_separation_of_lateLinkedRecords P g εP6
  obtain ⟨_c₀w, -, Cbw, Rnw, ζw, δ₀w, m₀w, hCbw, hζw, hδ₀w, hRnw, hm₀w, hWr⟩ :=
    EventData.ObservedHistory.canonicalLateTimeCore_of_outer_two_level_time.{u}
  obtain ⟨_c₀r, -, Cbr, Rnr, ζr, δ₀r, m₀r, hCbr, hζr, hδ₀r, hRnr, hm₀r, -, hB⟩ :=
    EventData.ObservedHistory.exists_joint_prefix_coarse_constants_closed_target_noncollapsed.{u}
  refine ⟨fun Γ Γf => min (εP6 Γ Γf) (min DifferentialGeometry.RicciFlow.LongTime.εProf.{u}
        (DifferentialGeometry.RicciFlow.LongTime.epsilon0 Γf.epsilon (DifferentialGeometry.RicciFlow.LongTime.chainC1 Γf)
          (DifferentialGeometry.RicciFlow.LongTime.chainC2 Γf) P)),
    fun Γ Γf => lt_min (hεP6 Γ Γf) (lt_min DifferentialGeometry.RicciFlow.LongTime.εProf_pos.{u}
      (DifferentialGeometry.RicciFlow.LongTime.epsilon0_pos.{u} _ _ _ _)), ?_⟩
  intro pB Γ Γf hfine hs hW Cdist εReserve T hcert hS F _q hF _hq _hLate hcap hacc₂ hrad hord hcol
  have hacc' : pB.modelAccuracy ≤ min (εP6 Γ Γf) (min DifferentialGeometry.RicciFlow.LongTime.εProf.{u}
      (DifferentialGeometry.RicciFlow.LongTime.epsilon0 Γf.epsilon (DifferentialGeometry.RicciFlow.LongTime.chainC1 Γf)
        (DifferentialGeometry.RicciFlow.LongTime.chainC2 Γf) P)) := hacc₂
  have hacc : pB.modelAccuracy ≤ εP6 Γ Γf := hacc'.trans (min_le_left _ _)
  obtain ⟨-, hε11, -, hεX, hεN, hεc⟩ := DifferentialGeometry.RicciFlow.LongTime.joint_gates_of_closedBirth.{u} hs hW
  obtain ⟨F₀, q, -, records, ⟨hF₀, hq, -⟩, -, -, ⟨-, -, hδ₀⟩, ⟨-, hrcs, -, hP5L₀⟩, -, hTD, -, -,
    hnom⟩ := id hS
  have hFF : F = F₀ := DifferentialGeometry.RicciFlow.LongTime.rawSurgery_ext (hF.trans hF₀.symm)
  subst F₀
  have hLate := hP5L₀
  have hOS := DifferentialGeometry.RicciFlow.LongTime.outerSupply_twoLevel hS hfine F q hF hq
    (le_refl (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γ)) (le_refl (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γ))
    (le_refl Γ.Ctime)
  have hcan₁ := DifferentialGeometry.RicciFlow.LongTime.historyCanonicalSupply_mono_all
    (DifferentialGeometry.RicciFlow.LongTime.hcan1_of_scrsPlus_fine hS hfine F q hF hq) le_rfl
    (DifferentialGeometry.RicciFlow.LongTime.p6FineEta_lt_eleventh Γ)
    (le_max_left _ _ : DifferentialGeometry.RicciFlow.LongTime.p6BadC.{u} Γ ≤ DifferentialGeometry.RicciFlow.LongTime.p6Bad.{u} Γ)
    (le_max_left _ _ : DifferentialGeometry.RicciFlow.LongTime.p6BadC.{u} Γ ≤ DifferentialGeometry.RicciFlow.LongTime.p6Bad.{u} Γ)
  obtain ⟨hcb, hL1, hL2, -⟩ := hrestP_bad_numerics.{u} Γ
    (C1 := firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ) (C2 := secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ)
    (Ctime := retainedTimeCeiling.{u} Γ) le_rfl le_rfl le_rfl
  have hdom := DifferentialGeometry.RicciFlow.LongTime.badConstant_bounds_first_and_secondCeilings.{u} Γ
  have hc1 := DifferentialGeometry.RicciFlow.LongTime.one_le_badConstant.{u} Γ
  have hC1f : 1 ≤ max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ) :=
    le_add_of_le_of_nonneg (le_trans (by norm_num) (le_max_right _ _)) (Real.sqrt_nonneg _)
  have hC2f : 1 ≤ 1200 * p6Bad.{u} Γ := by linarith only [hc1]
  have hm1 : retainedTransitionMargin.{u} Γ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hE := EventData.ObservedHistory.transverse_estimate_of_late_linked_records (F := F) (qc := q) (ε := Γ.epsilon)
    (C1 := firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ) (C2 := secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ)
    (Ctime := retainedTimeCeiling.{u} Γ)
    (C1f := max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ))
    (C2f := 1200 * p6Bad.{u} Γ) (m := retainedTransitionMargin.{u} Γ)
    (η₁ := p6FineEta Γ.epsilon) (C1₁ := p6Bad.{u} Γ) (C2₁ := p6Bad.{u} Γ)
    (kk := max 2 ⌈Γ.epsilon⁻¹⌉₊) hP5L₀ hδ₀ Γ.epsilon_pos (p6FineEta_pos Γ.epsilon_pos)
    (DifferentialGeometry.RicciFlow.LongTime.thirteenK_mul_fineEta_le Γ.epsilon)
    (DifferentialGeometry.RicciFlow.LongTime.smallEta_le_backgroundJetSmallness Γ.epsilon)
    hc1 hc1 le_rfl le_rfl (min_le_left _ _) (min_le_right _ _) hdom.1 (by linarith only [hdom.2])
  obtain ⟨a₀, ha₀, hHI⟩ := exists_initial_hamilton_ivey_region_and_scalar_lower_bound_tower F
  have hP3 : CollarWindowSupply.{u} pB := ⟨hcol, hrad⟩
  have hprof : ModelConstraintsSupply pB εProf.{u} := by
    refine ⟨hacc'.trans ((min_le_right _ _).trans (min_le_left _ _)), hord, ?_⟩
    have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    have hrad' := hrad
    unfold capWindowRadius at hrad'
    linarith only [hte, hrad']
  have hfresh := hfresh_of_certifiedTower T hcert F hF q hq hP3 hprof
    (hacc'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨δ₀w', hδ₀w', hlew, hδCw⟩ := EventData.ObservedHistory.kernelDelta_shrink_all hCbw hδ₀w
  obtain ⟨δ₀r', hδ₀r', hler, hδCr⟩ := EventData.ObservedHistory.kernelDelta_shrink_all hCbr hδ₀r
  have hpc : SurgeryParamCompat q 2 :=
    paramCompat_q_of_requestCap hq (fun j => by
      have h0 := hcap j
      have hr := (T.block j).radius_pos
      have hc0 := (T.request j).accuracyCap
      have hcp : 0 < (T.request j).accuracyCap := (T.ready j).2.cap_pos
      nlinarith only [h0,
        mul_pos (mul_pos hcp hr) (pow_pos (show (0 : ℝ) < 3 by norm_num) j)])
  have hanti := hOS.1
  have hCtt : Γf.Ctime ≤ retainedTimeCeiling.{u} Γ :=
    (le_max_of_le_left hfine.2.2.2).trans
      (DifferentialGeometry.RicciFlow.LongTime.standardTimeCeiling_le_retainedTimeCeiling.{u} Γ)
  have hC2pos : (0 : ℝ) ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ := by
    have h1 := DifferentialGeometry.RicciFlow.LongTime.one_le_badConstant.{u} Γ
    have h2 : 1200000 * p6Bad.{u} Γ ≤ retainedSecondParameter.{u} Γ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3 := DifferentialGeometry.RicciFlow.LongTime.additional_term_le_second_closed_term_ceiling.{u} retainedSecondParameter.{u} Γ
    linarith only [h1, h2, h3]
  have hfineR :
      ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale
      := by
    intro D ζ m hζ
    obtain ⟨T₀', hT⟩ := hnom D ζ m hζ
    refine ⟨T₀', fun n => ?_⟩
    obtain ⟨p, -, -, -, -, hD, hζ', hm, rec', hlink, hrel⟩ := hT n
    exact ⟨p, hD, hζ', hm, rec', fun i hi b =>
      DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow_hasCanonicalWindow _ (hlink i hi b),
      fun i hi b => (hrel i hi).2.2.2.2.1 b⟩
  have hderC := DifferentialGeometry.RicciFlow.LongTime.timeDerivativeSupply_congr_mono hTD (fun _ _ => rfl) hCtt
  have hε11' : Γ.epsilon < 1 / 11 := hε11
  have hηpos : 0 < p6FineEta Γ.epsilon := p6FineEta_pos Γ.epsilon_pos
  have hη11 : p6FineEta Γ.epsilon < 1 / 11 := DifferentialGeometry.RicciFlow.LongTime.p6FineEta_lt_eleventh Γ
  let ΘJ : ℕ → ℝ := thetaJ.{u} records hrcs hanti hδ₀ hfineR ha₀ hHI Γ.epsilon_pos hε11'
    (retainedTimeCeiling.{u} Γ)
  let ΘJ8 : ℕ → ℝ := thetaJ.{u} records hrcs hanti hδ₀ hfineR ha₀ hHI hηpos hη11
    (retainedTimeCeiling.{u} Γ)
  let ΘFF : ℕ → ℝ := thetaF.{u} records hrcs hanti hδ₀ hfineR ha₀ hHI Γ.epsilon_pos hε11'
    (retainedTimeCeiling.{u} Γ)
  let ΘFF8 : ℕ → ℝ := thetaF.{u} records hrcs hanti hδ₀ hfineR ha₀ hHI hηpos hη11
    (retainedTimeCeiling.{u} Γ)
  have hspecF := hnotPackF_spec.{u} Γ.epsilon_pos hε11' (retainedTimeCeiling.{u} Γ)
  have hspecF8 := hnotPackF_spec.{u} hηpos hη11 (retainedTimeCeiling.{u} Γ)
  let NfF : ℕ → ℝ := hnotNfF.{u} Γ.epsilon_pos hε11' (retainedTimeCeiling.{u} Γ)
  let NfF8 : ℕ → ℝ := hnotNfF.{u} hηpos hη11 (retainedTimeCeiling.{u} Γ)
  let ThF : ℕ → ℝ := EventData.ObservedHistory.lateCanonicalCutoffThresholdWithConstants records hnom hδ₀ hanti ha₀
    (hnotRnF.{u} Γ.epsilon_pos hε11' (retainedTimeCeiling.{u} Γ))
    (hnotζF.{u} Γ.epsilon_pos hε11' (retainedTimeCeiling.{u} Γ))
    (hnotδF.{u} Γ.epsilon_pos hε11' (retainedTimeCeiling.{u} Γ))
    (hnotmF.{u} Γ.epsilon_pos hε11' (retainedTimeCeiling.{u} Γ)) hspecF.2.1 hspecF.2.2.2.2.2.1
  let ThF8 : ℕ → ℝ := EventData.ObservedHistory.lateCanonicalCutoffThresholdWithConstants records hnom hδ₀ hanti ha₀
    (hnotRnF.{u} hηpos hη11 (retainedTimeCeiling.{u} Γ))
    (hnotζF.{u} hηpos hη11 (retainedTimeCeiling.{u} Γ))
    (hnotδF.{u} hηpos hη11 (retainedTimeCeiling.{u} Γ))
    (hnotmF.{u} hηpos hη11 (retainedTimeCeiling.{u} Γ)) hspecF8.2.1 hspecF8.2.2.2.2.2.1
  obtain ⟨Tδ, hTδ⟩ : ∃ Tδ : ℕ → ℝ, ∀ (n : ℕ) (s : ℝ), Tδ n ≤ s →
      q.delta s ≤ 1 / ((n : ℝ) + 1) := by
    have h : ∀ n : ℕ, ∃ T : ℝ, ∀ s, T ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1) := fun n =>
      Filter.eventually_atTop.mp (hδ₀.eventually (ge_mem_nhds (by positivity)))
    choose Tδ h using h
    exact ⟨Tδ, h⟩
  obtain ⟨T₀, hT₀m, hbw, hbr, hbF, hbF8, hbδ⟩ : ∃ T₀ : ℕ → ℝ, Monotone T₀ ∧
      (∀ n, max (fineLateThreshold (fun n => Cbw Γf.Ctime n)
        (fun n => Rnw Γf.Ctime n) (fun n => ζw Γf.Ctime n) (fun n => δ₀w' Γf.Ctime n)
        (fun n => m₀w Γf.Ctime n) a₀ records hnom hδ₀ hanti n)
        (max (lateLambdaThr q hδ₀) (recentThr hrcs n)) ≤ T₀ n) ∧
      (∀ n, max (fineLateThreshold (fun n => Cbr Γf.Ctime n)
        (fun n => Rnr Γf.Ctime n) (fun n => ζr Γf.Ctime n) (fun n => δ₀r' Γf.Ctime n)
        (fun n => m₀r Γf.Ctime n) a₀ records hnom hδ₀ hanti n)
        (max (lateLambdaThr q hδ₀) (recentThr hrcs n)) ≤ T₀ n) ∧
      (∀ n, max (ΘFF n) (max (ThF n) (max (recentThrN hrcs NfF n)
        (max (lateLambdaThr q hδ₀) (recentThr hrcs n)))) ≤ T₀ n) ∧
      (∀ n, max (ΘFF8 n) (max (ThF8 n) (max (recentThrN hrcs NfF8 n)
        (max (lateLambdaThr q hδ₀) (recentThr hrcs n)))) ≤ T₀ n) ∧
      ∀ n, max (Tδ n) (max (ΘJ n) (max (ΘJ8 n)
        (recentThrN hrcs (fun m : ℕ => (m : ℝ) + 1) n))) ≤ T₀ n := by
    have key := common_T₀
      (fun n => max (fineLateThreshold (fun n => Cbw Γf.Ctime n)
        (fun n => Rnw Γf.Ctime n) (fun n => ζw Γf.Ctime n) (fun n => δ₀w' Γf.Ctime n)
        (fun n => m₀w Γf.Ctime n) a₀ records hnom hδ₀ hanti n)
        (max (lateLambdaThr q hδ₀) (recentThr hrcs n)))
      (fun n => max (fineLateThreshold (fun n => Cbr Γf.Ctime n)
        (fun n => Rnr Γf.Ctime n) (fun n => ζr Γf.Ctime n) (fun n => δ₀r' Γf.Ctime n)
        (fun n => m₀r Γf.Ctime n) a₀ records hnom hδ₀ hanti n)
        (max (lateLambdaThr q hδ₀) (recentThr hrcs n)))
      (fun n => max (ΘFF n) (max (ThF n) (max (recentThrN hrcs NfF n)
        (max (lateLambdaThr q hδ₀) (recentThr hrcs n)))))
      (fun n => max (max (ΘFF8 n) (max (ThF8 n) (max (recentThrN hrcs NfF8 n)
        (max (lateLambdaThr q hδ₀) (recentThr hrcs n)))))
        (max (Tδ n) (max (ΘJ n) (max (ΘJ8 n)
          (recentThrN hrcs (fun m : ℕ => (m : ℝ) + 1) n)))))
    exact ⟨_, key.1, key.2.1, key.2.2.1, key.2.2.2.1,
      fun n => (le_max_left _ _).trans (key.2.2.2.2 n),
      fun n => (le_max_right _ _).trans (key.2.2.2.2 n)⟩
  have hT₀δ : ∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1) :=
    fun n s hs => hTδ n s (((le_max_left _ _).trans (hbδ n)).trans hs)
  have hbwJ : ∀ n, ΘJ n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbδ n))
  have hbrJ : ∀ n, ΘJ8 n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbδ n)))
  have hbRN : ∀ n, recentThrN hrcs (fun m : ℕ => (m : ℝ) + 1) n ≤ T₀ n :=
    fun n => (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (hbδ n)))
  have hbFF : ∀ n, ΘFF n ≤ T₀ n := fun n => (le_max_left _ _).trans (hbF n)
  have hbThF : ∀ n, ThF n ≤ T₀ n := fun n =>
    (le_max_left _ _).trans ((le_max_right _ _).trans (hbF n))
  have hbNfF : ∀ n, recentThrN hrcs NfF n ≤ T₀ n := fun n =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbF n)))
  have hbFF8 : ∀ n, ΘFF8 n ≤ T₀ n := fun n => (le_max_left _ _).trans (hbF8 n)
  have hbThF8 : ∀ n, ThF8 n ≤ T₀ n := fun n =>
    (le_max_left _ _).trans ((le_max_right _ _).trans (hbF8 n))
  have hbNfF8 : ∀ n, recentThrN hrcs NfF8 n ≤ T₀ n := fun n =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbF8 n)))
  have hbwThr : ∀ n, fineLateThreshold (fun n => Cbw Γf.Ctime n) (fun n => Rnw Γf.Ctime n)
      (fun n => ζw Γf.Ctime n) (fun n => δ₀w' Γf.Ctime n) (fun n => m₀w Γf.Ctime n) a₀ records
      hnom hδ₀ hanti n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans (hbw n)
  have hbwLam : ∀ n, lateLambdaThr q hδ₀ ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbw n))
  have hbwRec : ∀ n, recentThr hrcs n ≤ T₀ n :=
    fun n => (le_max_right _ _).trans ((le_max_right _ _).trans (hbw n))
  let X : EventData.ObservedHistory.CanonicalCutoffConfiguration P g := EventData.ObservedHistory.CanonicalCutoffConfiguration.ofEngine Γ F q records T₀
  have hE4w : EventData.ObservedHistory.HgwResE4 F q Γ.epsilon (firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ)
      (secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ) (retainedTimeCeiling.{u} Γ) Γf.Ctime T₀ (fun _ => (0 : ℝ))
      Cbw Rnw ζw δ₀w' m₀w a₀ :=
    EventData.ObservedHistory.hgwResE4_of_engine Γ.epsilon_pos hε11' hεX hεN hεc
      (EventData.ObservedHistory.csSeq_le_C1_ceiling.{u} Γ le_rfl) (EventData.ObservedHistory.csSeq_le_C2_ceiling.{u} Γ le_rfl)
      (EventData.ObservedHistory.ctSeq_le_Ctime_ceiling.{u} Γ le_rfl) hC2pos hanti hderC hfresh records hrcs hδ₀ hfineR
      ha₀ hHI hT₀δ hbwJ hpc hbRN hbwLam
  have hE4r : EventData.ObservedHistory.localGapDepthExtensionResidualAtEightRadiusWithRefinedCeiling F q Γ.epsilon (firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ)
      (secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ) (retainedTimeCeiling.{u} Γ) Γf.Ctime T₀ (fun _ => (0 : ℝ))
      Cbr Rnr ζr δ₀r' m₀r a₀ :=
    EventData.ObservedHistory.localGapDepthExtensionResidualAtEightRadiusWithRefinedCeiling_of_recentCutoffSupply Γ.epsilon_pos hεX hεN hεc hηpos hη11
      (EventData.ObservedHistory.csSeq_le_fine_ceiling.{u} Γ) (EventData.ObservedHistory.ctSeq_le_fine_ceiling.{u} Γ) hC2pos hanti hderC
      hfresh records hrcs hδ₀ hfineR ha₀ hHI hT₀δ hbrJ hpc hbRN hbwLam
  have sJ := EventData.ObservedHistory.local_gap_cutoff_of_fresh_cutoff_records Cbw Rnw ζw δ₀w' m₀w hCbw
    (fun C n => (hζw C n).1) (fun C n => (hδ₀w' C n).1) hanti hδ₀ records hnom hrcs hTD ha₀ hHI
    hbwThr
    hE4w.1
    hδCw
    hbwLam
    (kappa_noncollapsing_at_four_radius_of_driver (T₀ := X.T₀) (Qt := X.Qt) (a₀ := a₀) Cbw Rnw ζw δ₀w' m₀w hanti
      hfresh hC2pos records hE4w.2.1) hfresh
    (by
      intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 hT0k
        seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
      refine ⟨?_, hE4w.2.2 A hA ind Tno pTo r hr h1 h2 h3 h4
        aSeed haT h5 h6 h7 hT0k seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13⟩
      intro p recordsK hcan hδW hacc' hrad' hord' hJ7b hJ8 hwit n i hi b
      have hTno : ∀ k, (Tno k : ℝ) = c k * (Tn k : ℝ) := fun k => by
        have : (Tn k : ℝ) = (Tno k : ℝ) / c k := rfl
        rw [this]; field_simp [(hc k).ne']
      exact j6_of_recent_seq records hrcs hanti hδ₀ ind (T₀ := T₀) (c := c)
        (σ := fun k => (σ k : ℝ)) (L := L) (R := R) (Tn := fun k => (Tn k : ℝ))
        (Tno := fun k => (Tno k : ℝ)) hbwRec (fun k => hbwLam k)
        (fun k => by
          have h5k := h5 k
          have := hT0k k
          have hk := hc k
          have hT := hTno k
          nlinarith only [h5k, this, hk, hT])
        hc hTno (fun k => (Tno k).2.1) (fun k => h2 k) a9 hR1
        (fun k => by
          have := sel_orig_of_rescale q (hc k) (Tno := (Tno k : ℝ)) (a8 k)
          rw [div_eq_mul_inv] at this
          exact this)
        recordsK hwit n i hi b)
  have hbrThr : ∀ n, fineLateThreshold (fun n => Cbr Γf.Ctime n) (fun n => Rnr Γf.Ctime n)
      (fun n => ζr Γf.Ctime n) (fun n => δ₀r' Γf.Ctime n) (fun n => m₀r Γf.Ctime n) a₀ records
      hnom hδ₀ hanti n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans (hbr n)
  have hbrLam : ∀ n, lateLambdaThr q hδ₀ ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbr n))
  have hbrRec : ∀ n, recentThr hrcs n ≤ T₀ n :=
    fun n => (le_max_right _ _).trans ((le_max_right _ _).trans (hbr n))
  have sJ8 := EventData.ObservedHistory.exists_cutoff_records_and_scalar_control_with_radius_bound_of_slab_estimates_and_kappaSeedWindow Cbr Rnr ζr δ₀r' m₀r hCbr
    (fun C n => (hζr C n).1) (fun C n => (hδ₀r' C n).1) hanti hδ₀ records hnom hrcs hTD ha₀ hHI
    hbrThr
    hE4r.1
    hδCr
    hbrLam
    (event_kappa_lower_bound_of_driver_of_scalar_curvature_ge_eight_mul (T₀ := X.T₀) (Qt := X.Qt) (a₀ := a₀) Cbr Rnr ζr δ₀r' m₀r
      hanti
      hfresh hC2pos records hE4r.2.1) hfresh
    (by
      intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 hT0k
        seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
      refine ⟨?_, hE4r.2.2 A hA ind Tno pTo r hr h1 h2 h3 h4
        aSeed haT h5 h6 h7 hT0k seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13⟩
      intro p recordsK hcan hδW hacc' hrad' hord' hJ7b hJ8 hwit n i hi b
      have hTno : ∀ k, (Tno k : ℝ) = c k * (Tn k : ℝ) := fun k => by
        have : (Tn k : ℝ) = (Tno k : ℝ) / c k := rfl
        rw [this]; field_simp [(hc k).ne']
      exact j6_of_recent_seq records hrcs hanti hδ₀ ind (T₀ := T₀) (c := c)
        (σ := fun k => (σ k : ℝ)) (L := L) (R := R) (Tn := fun k => (Tn k : ℝ))
        (Tno := fun k => (Tno k : ℝ)) hbrRec (fun k => hbrLam k)
        (fun k => by
          have h5k := h5 k
          have := hT0k k
          have hk := hc k
          have hT := hTno k
          nlinarith only [h5k, this, hk, hT])
        hc hTno (fun k => (Tno k).2.1) (fun k => h2 k) a9 hR1
        (fun k => by
          have := sel_orig_of_rescale q (hc k) (Tno := (Tno k : ℝ)) (a8 k)
          rw [div_eq_mul_inv] at this
          exact this)
        recordsK hwit n i hi b)
  have sF := EventData.ObservedHistory.local_curvature_radius_gap_of_canonical_depth_crossing_residual hanti hδ₀ records hnom hTD hCtt ha₀ hHI NfF
    (hnotζF.{u} Γ.epsilon_pos hε11' (retainedTimeCeiling.{u} Γ))
    (hnotRnF.{u} Γ.epsilon_pos hε11' (retainedTimeCeiling.{u} Γ))
    (hnotδF.{u} Γ.epsilon_pos hε11' (retainedTimeCeiling.{u} Γ))
    (hnotmF.{u} Γ.epsilon_pos hε11' (retainedTimeCeiling.{u} Γ)) hspecF.2.1 hspecF.2.2.1
    hspecF.2.2.2.1 hspecF.2.2.2.2.2.1 hspecF.2.2.2.2.2.2.1 hspecF.2.2.2.2.2.2.2 hbThF
    hrcs hbNfF hbwLam
    (EventData.ObservedHistory.terminal_kappa_lower_bound_of_restricted_records (T₀ := X.T₀) (Qt := X.Qt) (a₀ := a₀) hanti hfresh hC2pos
      records (forall_subseq_depthExtendable_of_recentCutoffSupplyOnTerminalSlab (Qt := fun _ => (0 : ℝ)) Γ.epsilon_pos hε11' hεX hεN hεc
        (DifferentialGeometry.RicciFlow.LongTime.hn_dominated.{u} Γ).1 (DifferentialGeometry.RicciFlow.LongTime.hn_dominated.{u} Γ).2.1
        (DifferentialGeometry.RicciFlow.LongTime.hn_dominated.{u} Γ).2.2 hC2pos hanti hderC hfresh hrcs hδ₀ hfineR
        ha₀ hHI hT₀δ hbFF hbRN hbwLam))
    (EventData.ObservedHistory.event_slab_kappa_lower_bound_of_restricted_records hanti hfresh records)
    (residual_conditions_of_estimates (Qt := fun _ => (0 : ℝ)) Γ.epsilon_pos hε11' hεX hεN hεc
      (DifferentialGeometry.RicciFlow.LongTime.hn_dominated.{u} Γ).1 (DifferentialGeometry.RicciFlow.LongTime.hn_dominated.{u} Γ).2.1
      (DifferentialGeometry.RicciFlow.LongTime.hn_dominated.{u} Γ).2.2 hC2pos hanti hderC hfresh hrcs hδ₀ hfineR
      ha₀ hHI hT₀δ hbFF hbRN hbwLam)
  have sF8 := EventData.ObservedHistory.local_curvature_radius_gap_with_spatial_ceilings_of_canonical_depth_crossing_residual_with_spatial_ceilings hanti hδ₀ records hnom hTD hCtt ha₀ hHI NfF8
    (hnotζF.{u} hηpos hη11 (retainedTimeCeiling.{u} Γ))
    (hnotRnF.{u} hηpos hη11 (retainedTimeCeiling.{u} Γ))
    (hnotδF.{u} hηpos hη11 (retainedTimeCeiling.{u} Γ))
    (hnotmF.{u} hηpos hη11 (retainedTimeCeiling.{u} Γ)) hspecF8.2.1 hspecF8.2.2.1
    hspecF8.2.2.2.1 hspecF8.2.2.2.2.2.1 hspecF8.2.2.2.2.2.2.1 hspecF8.2.2.2.2.2.2.2 hbThF8
    hrcs hbNfF8 hbwLam
    (EventData.ObservedHistory.terminal_kappa_lower_bound_of_restricted_records_of_scalar_curvature_ge_eight_mul (T₀ := X.T₀) (Qt := X.Qt) (a₀ := a₀) hanti hfresh
      hC2pos records
      (forall_subseq_depthExtendable_of_recentCutoffSupplyOnTerminalSlabWithCurvatureLowerBound (Cg := 8) (by norm_num) (Qt := fun _ => (0 : ℝ))
        (C1 := firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ) (C2 := secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ)
        (εb := p6FineEta Γ.epsilon)
        (C1b := p6Coarse.{u} (p6FineEta Γ.epsilon))
        (C2b := p6Coarse.{u} (p6FineEta Γ.epsilon))
        (Ctimeb := (p6Coarse.{u} (p6FineEta Γ.epsilon)).toNNReal)
        Γ.epsilon_pos hεX hεN hεc hηpos hη11
        (DifferentialGeometry.RicciFlow.LongTime.hn_dominated_fine.{u} Γ).1
        (DifferentialGeometry.RicciFlow.LongTime.hn_dominated_fine.{u} Γ).1
        (DifferentialGeometry.RicciFlow.LongTime.hn_dominated_fine.{u} Γ).2.1 hC2pos hanti hderC hfresh hrcs hδ₀
        hfineR ha₀ hHI hT₀δ hbFF8 hbRN hbwLam))
    (EventData.ObservedHistory.event_slab_kappa_lower_bound_of_restricted_records_of_scalar_curvature_ge_eight_mul hanti hfresh records)
    (fine_residual_conditions_of_estimates (Qt := fun _ => (0 : ℝ)) Γ.epsilon_pos hεX hεN hεc hηpos hη11
      (DifferentialGeometry.RicciFlow.LongTime.hn_dominated_fine.{u} Γ).1
      (DifferentialGeometry.RicciFlow.LongTime.hn_dominated_fine.{u} Γ).2.1 hC2pos hanti hderC hfresh hrcs hδ₀
      hfineR ha₀ hHI hT₀δ hbFF8 hbRN hbwLam)
  have hder := hderivL hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord rfl
      rfl rfl rfl rfl
  obtain ⟨Cgrad, hgrad⟩ := hgradL hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord
      rfl rfl rfl rfl rfl
  have hfoot := eventually_nonempty_bufferedFootprintData_of_freshHamiltonIveyCanonicalCore (P := P) (g := g) (F := F)
    (ε := Γ.epsilon)
    (C1 := firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ) (C2 := secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ)
    (Ctime := retainedTimeCeiling.{u} Γ) (q := q)
    (C1f := max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ))
    (C2f := 1200 * p6Bad.{u} Γ) (m := retainedTransitionMargin.{u} Γ) (kk := max 2 ⌈Γ.epsilon⁻¹⌉₊)
    (Cg := Cgsel Γ Γf) (Cder := retainedTimeCeiling.{u} Γ) (Cgrad := Cgrad) hεc
    (hinit hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord)
    (hrecT hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord)
    (hmargin hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord rfl rfl rfl rfl)
    (hrecords hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord rfl rfl rfl rfl)
    hder hgrad (min_le_right _ _) hcol
    T hcert hF hq hacc' hrad hord
    (hdistLA hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord hcol rfl rfl rfl rfl)
    (hscaleSep hfine hs hW Cdist εReserve T hcert hS F q hF hq hLate hacc hrad hord rfl rfl rfl rfl)
    Γ.epsilon_pos hε11 hC1f hC2f (DifferentialGeometry.RicciFlow.LongTime.retainedTransitionMargin_pos.{u} Γ) hm1 le_rfl
  have hrest := (hB Γ.epsilon Γ.epsilon_pos hε11 hW hW hεX hεN hεc).2
    (C1 := X.C1) (C2 := X.C2)
    (Ctime := X.Ctime)
    (DifferentialGeometry.RicciFlow.LongTime.coarse_le.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.coarse_le_retainedSecondCeiling.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.coarseConstant_toNNReal_le_retainedTimeCeiling.{u} Γ)
    (P := P) (g := g) (F := X.F) (q := X.q)
    (C1f := max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ))
    (C2f := 1200 * p6Bad.{u} Γ) (m := retainedTransitionMargin.{u} Γ) (kk := max 2 ⌈Γ.epsilon⁻¹⌉₊)
    Γf.Ctime X.T₀ X.Qt (cb := p6Bad.{u} Γ) hcb hL1 hL2
    hOS.1 hT₀m monotone_const hCtt
    (EventData.ObservedHistory.local_gap_estimate_at_eight_radius_mono_delta hler sJ8)
    sF
    sF8
    (EventData.ObservedHistory.capWindow_witness_of_late_linked_records Γ hP5L₀)
    (EventData.ObservedHistory.seed_distance_le_at_event_time_of_standard_ceiling P g (max 2 ⌈Γ.epsilon⁻¹⌉₊) εP6 hfine hs hW Cdist εReserve T hcert hS F q hF
      hq
        hacc hrad hord
      rfl rfl rfl rfl rfl rfl rfl)
    hfoot hE hcan₁ (DifferentialGeometry.RicciFlow.LongTime.retainedTwoLevelDomination.{u} Γ).2.2
  exact hWr X.ε T hS hfine rfl hs hW (F := X.F) (q := X.q) hF hq
    (Ctime := X.Ctime) rfl rfl
    (DifferentialGeometry.RicciFlow.LongTime.birthTime_and_coarseConstant_le_retainedTimeCeiling.{u} Γ).1
    (DifferentialGeometry.RicciFlow.LongTime.birthTime_and_coarseConstant_le_retainedTimeCeiling.{u} Γ).2
    Γf.Ctime X.T₀ X.Qt hT₀m monotone_const hCtt
    (EventData.ObservedHistory.local_gap_estimate_at_four_radius_mono_delta hlew sJ)
    hrest

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime
