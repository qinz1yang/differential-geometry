import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusRegisterPacket
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusStageCloud
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusStageSlot
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainE

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torMS_FXC1

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

theorem exists_torus_register_chainEJA_OFC (K : ℕ) :
    ∃ (T : ClosedThresholdsV4 (earlyDataSharedV4 K))
      (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
      (hlc : T.lc18 ≤ threeSplittingExclusionThreshold.{0, 0}),
      ∀ (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) (Kf : ℕ) (δ εr Λz : ℝ),
        0 ≤ εr → εr < R.later.err.co.ε₀ →
        20 * Λz ≤ T.T₀Low R.stage R.later.circle R.later.excl R.later.err R.later.scale
          R.later.split.b R.later.split.β₁ →
        ∀ x₀ : torRegTorus_OFC R,
          ∃ C : Gaf02ChainEJA (torRegPackets_OFC R hT hlc Kf δ εr Λz)
              K (fun j => (earlyDataSharedV4 K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
              R.stage.e R.stage.c (stageCwAt_V4C R.stage) (registerCadj_RGC K),
            C.x₀ = x₀ ∧
            torRegOrigin_OFC R ∈ (torRegPackets_OFC R hT hlc Kf δ εr Λz).circle.centres ∧
            torRegOrigin_OFC R ∈ gafStageCore
              (torRegPackets_OFC R hT hlc Kf δ εr Λz).toLocalChartFamily
              (torRegPackets_OFC R hT hlc Kf δ εr Λz).zero 0 ∧
            (gafCloud (torRegPackets_OFC R hT hlc Kf δ εr Λz).toLocalChartFamily
              (torRegPackets_OFC R hT hlc Kf δ εr Λz).zero 0).Nonempty ∧
            ∃ O, C.toChain.slot 0 = Gaf02StageSlot.active O := by
  have h := exists_chainEStrategy_RGC K (closedStrategyCompleteV4C (earlyDataSharedV4 K))
  obtain ⟨U', h2⟩ := h
  have hb := U'.withTorusCap_below_OFC
  have hbU := hb.trans_VAL6 h2.1.below_VAL6
  refine ⟨U'.withTorusCap_OFC, hbU, U'.withTorusCap_lc18_OFC, ?_⟩
  intro R Kf δ εr Λz hεr hεr' hΛz x₀
  let P := torRegPackets_OFC R hbU U'.withTorusCap_lc18_OFC Kf δ εr Λz
  have hC := h2.2 _ hb R P hεr hεr' hΛz x₀
  obtain ⟨C, hCx⟩ := hC
  have hj : torRegOrigin_OFC R ∈ P.circle.centres :=
    torRegPackets_origin_mem_OFC R hbU U'.withTorusCap_lc18_OFC (Kf := Kf) (δ := δ)
      (εr := εr) (Λz := Λz)
  have hcore := gafCloud_zero_nonempty_FXC1 P.toLocalChartFamily P.zero hj (by
    rw [torRegPackets_origin_coord_OFC, norm_zero]
    norm_num)
  have hO := slot_zero_active_FXC1 C.toChain hj
  exact ⟨C, hCx, hj, hcore.1, hcore.2, hO⟩

end DifferentialGeometry.Geometry.Collapse
