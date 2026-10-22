import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusLpa02RegisterFXT
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusRegisterChain
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainStagesCutOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainZeroExit74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSmoothBases

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torMS_FXC1

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

theorem exists_torus_source_FXT (K : ℕ) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)) ∧
      T.lc18 ≤ threeSplittingExclusionThreshold.{0, 0} ∧
      ∃ (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) (δ εr Λz : ℝ), εr ≤ 1 / 8 ∧
        Nonempty (ClosedChainEZRowsSource_RGC K R (torRegModelF_FXR R) δ εr Λz) := by
  obtain ⟨U', h2⟩ := exists_chainEStrategy_RGC K (closedStrategyCompleteV4C (earlyDataSharedV4 K))
  have hb := U'.withTorusCap_below_OFC
  have hbU := hb.trans_VAL6 h2.1.below_VAL6
  have hb' : ClosedStrategyBelowV4 U'.withTorusCap_OFC.withTorusV_FXT U' :=
    ClosedThresholdsV4.withTorusV_below_FXT hb
  have hT' : ClosedStrategyBelowV4 U'.withTorusCap_OFC.withTorusV_FXT
      (closedStrategyCompleteV4C (earlyDataSharedV4 K)) :=
    ClosedThresholdsV4.withTorusV_below_FXT hbU
  have hlc' : U'.withTorusCap_OFC.withTorusV_FXT.lc18 ≤ threeSplittingExclusionThreshold.{0, 0} :=
    U'.withTorusCap_lc18_OFC
  have R : ClosedRegisterV4 (earlyDataSharedV4 K) U'.withTorusCap_OFC.withTorusV_FXT :=
    Classical.choice (exists_closedRegisterV4 (earlyDataSharedV4 K) _)
  have hε0 := R.later.ε₀_pos
  have hεr0 : 0 ≤ torErr_FXT R.later.err.co.ε₀ := (torErr_pos_FXT hε0).le
  have hεr1 : torErr_FXT R.later.err.co.ε₀ < R.later.err.co.ε₀ :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨U'.withTorusCap_OFC.withTorusV_FXT, hT', hlc', R, torCone_FXT R.later.err.co.ε₀,
    torErr_FXT R.later.err.co.ε₀, U'.withTorusCap_OFC.withTorusV_FXT.T₀Low R.stage R.later.circle
      R.later.excl R.later.err R.later.scale R.later.split.b R.later.split.β₁ / 20,
    min_le_right _ _, ?_⟩
  obtain ⟨C, -⟩ := h2.2 _ hb' R
    (torRegPacketsF_RHB R hT' hlc' K (torCone_FXT R.later.err.co.ε₀)
      (torErr_FXT R.later.err.co.ε₀) (U'.withTorusCap_OFC.withTorusV_FXT.T₀Low R.stage
        R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
        R.later.split.β₁ / 20)) hεr0 hεr1 (by linarith) (torPi_FXC1 _ 0)
  exact ⟨⟨torRegClosedFamilyInstanceF_FXR R hT' hlc' K (torCone_FXT R.later.err.co.ε₀)
    (torErr_FXT R.later.err.co.ε₀) _ (R.torRegLpa02Witness_FXT K), C⟩⟩

theorem torSource_closedStages_FXT (K : ℕ) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)) ∧
      ∃ (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) (δ εr Λz : ℝ)
        (S : ClosedChainEZRowsSource_RGC K R (torRegModelF_FXR R) δ εr Λz) (hεr : εr < 1 / 2)
        (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K))),
        Nonempty (ClosedStageGeometryU74 (S.goodCut_OCL S.bases74 hT hεr)
            (S.zsp02SmoothExit74 hεr)) ∧
          Nonempty (StageCutChoice74 (assembleStages74 (torRegModelF_FXR R)
            (S.zsp02SmoothExit74 hεr).rows (S.slimStage_OCL S.smoothBases74)
            (S.edgeStage74 S.smoothBases74) (S.circleStage_OCL S.smoothBases74))) := by
  obtain ⟨T, hT, -, R, δ, εr, Λz, hεr, ⟨S⟩⟩ := exists_torus_source_FXT K
  have hεr' : εr < 1 / 2 := by linarith
  exact ⟨T, hT, R, δ, εr, Λz, S, hεr', hT,
    ⟨S.closedStagesAt_OCL S.bases74 hT hεr' S.smoothBases74 (S.zsp02SmoothExit74 hεr')⟩,
    ⟨S.cutAt_OCL S.bases74 hT hεr' S.smoothBases74 (S.zsp02SmoothExit74 hεr').rows⟩⟩

end DifferentialGeometry.Geometry.Collapse
