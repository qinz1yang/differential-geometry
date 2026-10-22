import DifferentialGeometry.Geometry.Collapse.FixtureC1.ChainCentreRecords
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusRegisterPacket
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainJA
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEJARealization
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEZeroFacesStandard
import DifferentialGeometry.Geometry.Fibration.ActualStageChainGaf06Row
import DifferentialGeometry.Geometry.Fibration.ActualStageChainGaf07RowStrong

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torMS_FXC1

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

theorem ClosedRegisterV4.torus_row_numbers_OFC {D : ClosedEarlyData} {T : ClosedThresholdsV4 D}
    (R : ClosedRegisterV4 D T) (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C D)) :
    R.β 2 ≤ 1 / 10000000 ∧ R.later.circle.γ + R.β 2 < 1 / 10 := by
  obtain ⟨-, hγ1, hβγ, hβ2⟩ := R.gram_request_of_below_V4C hT.complete_caps_V4C.2.2.1
  refine ⟨by norm_num at hβ2 ⊢; exact hβ2, by linarith⟩

section Rows

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  (R : ClosedRegisterV4 (earlyDataSharedV4 K) T)
  (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
  (hlc : T.lc18 ≤ threeSplittingExclusionThreshold.{0, 0}) {Kf : ℕ} {δ εr Λz : ℝ}
  (C : Gaf02ChainEJA (torRegPackets_OFC R hT hlc Kf δ εr Λz) K
    (fun j => (earlyDataSharedV4 K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt_V4C R.stage) (registerCadj_RGC K))

theorem torRegChain_records_OFC :
    type_of% (C.circle_centre_records_OFC (R.stage.Sig_pos 0)
      (torRegPackets_origin_mem_OFC R hT hlc) (torRegPackets_origin_coord_OFC R hT hlc)) :=
  C.circle_centre_records_OFC (R.stage.Sig_pos 0) (torRegPackets_origin_mem_OFC R hT hlc)
    (torRegPackets_origin_coord_OFC R hT hlc)

theorem torRegChain_gaf07_circle_OFC :
    type_of% (C.gaf07_circle_row_GAFD (R.torus_row_numbers_OFC hT).1
      (R.torus_row_numbers_OFC hT).2) ∧
    type_of% (C.toGaf02ChainE.gaf07_circle_piece_GAFD C.c_two_lt (R.torus_row_numbers_OFC hT).1
      (R.torus_row_numbers_OFC hT).2
      ⟨torRegOrigin_OFC R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem_OFC R hT hlc)⟩) ∧
    type_of% (C.toChain.gaf07_circle_chart_map_GAFD C.c_two_lt (R.torus_row_numbers_OFC hT).1
      (R.torus_row_numbers_OFC hT).2
      ⟨torRegOrigin_OFC R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem_OFC R hT hlc)⟩) ∧
    type_of% (C.toChain.gaf07_circle_local_trivial_GAFD C.c_two_lt
      (R.torus_row_numbers_OFC hT).1 (R.torus_row_numbers_OFC hT).2
      ⟨torRegOrigin_OFC R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem_OFC R hT hlc)⟩) ∧
    type_of% (C.gaf07_circle_bundle_GAFC (R.torus_row_numbers_OFC hT).1
      (R.torus_row_numbers_OFC hT).2) ∧
    type_of% C.gaf06_row_GAFD := by
  exact ⟨C.gaf07_circle_row_GAFD (R.torus_row_numbers_OFC hT).1
      (R.torus_row_numbers_OFC hT).2,
    C.toGaf02ChainE.gaf07_circle_piece_GAFD C.c_two_lt (R.torus_row_numbers_OFC hT).1
      (R.torus_row_numbers_OFC hT).2
      ⟨torRegOrigin_OFC R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem_OFC R hT hlc)⟩,
    C.toChain.gaf07_circle_chart_map_GAFD C.c_two_lt (R.torus_row_numbers_OFC hT).1
      (R.torus_row_numbers_OFC hT).2
      ⟨torRegOrigin_OFC R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem_OFC R hT hlc)⟩,
    C.toChain.gaf07_circle_local_trivial_GAFD C.c_two_lt
      (R.torus_row_numbers_OFC hT).1 (R.torus_row_numbers_OFC hT).2
      ⟨torRegOrigin_OFC R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem_OFC R hT hlc)⟩,
    C.gaf07_circle_bundle_GAFC (R.torus_row_numbers_OFC hT).1
      (R.torus_row_numbers_OFC hT).2,
    C.gaf06_row_GAFD⟩

theorem torRegChain_gaf07_strong_OFC (hK : 5 ≤ Kf)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (torRegTorus_OFC R) 3) :
    type_of% (C.gaf07_row_strong_GAFD (R.torus_row_numbers_OFC hT).1
      (R.torus_row_numbers_OFC hT).2 hK oM) :=
  C.gaf07_row_strong_GAFD (R.torus_row_numbers_OFC hT).1 (R.torus_row_numbers_OFC hT).2 hK oM

theorem torRegChain_edp01_OFC : type_of% C.toGaf02ChainE.edp01_GAFC :=
  C.toGaf02ChainE.edp01_GAFC

theorem torRegChain_zsp02_strong_OFC (hεr : εr < 1 / 2)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (torRegTorus_OFC R) 3) :
    (torRegPacketsZ_OFC R hT hlc Kf δ εr Λz oM).zero.centres = ∅ ∧
    type_of% (Gaf02ChainE.zsp02_row_strong_ZSP35
      (P := torRegPacketsZ_OFC R hT hlc Kf δ εr Λz oM) C.toGaf02ChainE hεr) :=
  ⟨rfl, Gaf02ChainE.zsp02_row_strong_ZSP35 (P := torRegPacketsZ_OFC R hT hlc Kf δ εr Λz oM)
    C.toGaf02ChainE hεr⟩

end Rows

end DifferentialGeometry.Geometry.Collapse
