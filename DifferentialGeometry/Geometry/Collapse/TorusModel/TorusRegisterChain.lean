module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusRegularChartFamily
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageClouds
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusStageRecords
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainE

public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem exists_torusRegisterChain_with_origin_in_circle_and_core (K : ℕ) :
    ∃ (T : ClosedStaticThresholds (earlyDataShared K))
      (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
      (hlc : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0}),
      ∀ (R : ClosedStaticRegister (earlyDataShared K) T) (Kf : ℕ) (δ εr Λz : ℝ),
        0 ≤ εr → εr < R.later.err.co.ε₀ →
        20 * Λz ≤ T.T₀Low R.stage R.later.circle R.later.excl R.later.err R.later.scale
          R.later.split.b R.later.split.β₁ →
        ∀ x₀ : torRegTorus R,
          ∃ C : StageChainWithAdjustmentBound (torusRegularChartFamily R hT hlc Kf δ εr Λz)
              K (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
              R.stage.e R.stage.c (stageCwAt R.stage) (registerCadj K),
            C.x₀ = x₀ ∧
            torRegOrigin R ∈ (torusRegularChartFamily R hT hlc Kf δ εr Λz).circle.centres ∧
            torRegOrigin R ∈ gafStageCore
              (torusRegularChartFamily R hT hlc Kf δ εr Λz).toLocalChartFamily
              (torusRegularChartFamily R hT hlc Kf δ εr Λz).zero 0 ∧
            (gafCloud (torusRegularChartFamily R hT hlc Kf δ εr Λz).toLocalChartFamily
              (torusRegularChartFamily R hT hlc Kf δ εr Λz).zero 0).Nonempty ∧
            ∃ O, C.toChain.slot 0 = StageSlot.active O := by
  have h := exists_chainEStrategy K (closedStrategyCompleteC (earlyDataShared K))
  obtain ⟨U', h2⟩ := h
  have hb := U'.withTorusCap_below
  have hbU := hb.transitive h2.1.below
  refine ⟨U'.withTorusCap, hbU, U'.withTorusCap_threeSplittingExclusionBound_le, ?_⟩
  intro R Kf δ εr Λz hεr hεr' hΛz x₀
  let P := torusRegularChartFamily R hbU U'.withTorusCap_threeSplittingExclusionBound_le Kf δ εr Λz
  have hC := h2.2 _ hb R P hεr hεr' hΛz x₀
  obtain ⟨C, hCx⟩ := hC
  have hj : torRegOrigin R ∈ P.circle.centres :=
    torusRegularChartFamily_origin_mem_circle R hbU U'.withTorusCap_threeSplittingExclusionBound_le (Kf := Kf) (δ := δ)
      (εr := εr) (Λz := Λz)
  have hcore := gafCloud_zero_nonempty P.toLocalChartFamily P.zero hj (by
    rw [torusRegularChartFamily_origin_coord, norm_zero]
    norm_num)
  have hO := slot_zero_active C.toChain hj
  exact ⟨C, hCx, hj, hcore.1, hcore.2, hO⟩

end DifferentialGeometry.Geometry.Collapse
