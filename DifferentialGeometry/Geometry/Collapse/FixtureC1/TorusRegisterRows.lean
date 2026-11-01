import DifferentialGeometry.Geometry.Collapse.FixtureC1.ChainCentreRecords
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusRegularChartFamily
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainJA
import DifferentialGeometry.Geometry.Fibration.StageChainEJARealization
import DifferentialGeometry.Geometry.Fibration.StageChainEZeroFacesStandard
import DifferentialGeometry.Geometry.Fibration.StageChainGaf06Row
import DifferentialGeometry.Geometry.Fibration.StageChainGaf07RowStrong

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

attribute [local instance] torMS

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

theorem ClosedStaticRegister.torus_row_numbers {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) (hT : ClosedStrategyBelow T (closedStrategyCompleteC D)) :
    R.β 2 ≤ 1 / 10000000 ∧ R.later.circle.γ + R.β 2 < 1 / 10 := by
  obtain ⟨-, hγ1, hβγ, hβ2⟩ := R.gram_request_of_below hT.complete_caps.2.2.1
  refine ⟨by norm_num at hβ2 ⊢; exact hβ2, by linarith⟩

section Rows

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  (R : ClosedStaticRegister (earlyDataShared K) T)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hlc : T.lc18 ≤ threeSplittingExclusionThreshold.{0, 0}) {Kf : ℕ} {δ εr Λz : ℝ}
  (C : Gaf02ChainEJA (torRegPackets R hT hlc Kf δ εr Λz) K
    (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt R.stage) (registerCadj K))

theorem torRegChain_records :
    type_of% (C.circle_centre_records (R.stage.Sig_pos 0)
      (torRegPackets_origin_mem R hT hlc) (torRegPackets_origin_coord R hT hlc)) :=
  C.circle_centre_records (R.stage.Sig_pos 0) (torRegPackets_origin_mem R hT hlc)
    (torRegPackets_origin_coord R hT hlc)

theorem torus_regular_chain_circle_rows :
    type_of% (C.circle_row (R.torus_row_numbers hT).1
      (R.torus_row_numbers hT).2) ∧
    type_of% (C.toGaf02ChainE.circle_piece C.c_two_lt (R.torus_row_numbers hT).1
      (R.torus_row_numbers hT).2
      ⟨torRegOrigin R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem R hT hlc)⟩) ∧
    type_of% (C.toChain.circle_chart_map C.c_two_lt (R.torus_row_numbers hT).1
      (R.torus_row_numbers hT).2
      ⟨torRegOrigin R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem R hT hlc)⟩) ∧
    type_of% (C.toChain.circle_local_trivial C.c_two_lt
      (R.torus_row_numbers hT).1 (R.torus_row_numbers hT).2
      ⟨torRegOrigin R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem R hT hlc)⟩) ∧
    type_of% (C.circleFiberBundle (R.torus_row_numbers hT).1
      (R.torus_row_numbers hT).2) ∧
    type_of% C.marker_cutoff_and_coordinate_bounds := by
  exact ⟨C.circle_row (R.torus_row_numbers hT).1
      (R.torus_row_numbers hT).2,
    C.toGaf02ChainE.circle_piece C.c_two_lt (R.torus_row_numbers hT).1
      (R.torus_row_numbers hT).2
      ⟨torRegOrigin R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem R hT hlc)⟩,
    C.toChain.circle_chart_map C.c_two_lt (R.torus_row_numbers hT).1
      (R.torus_row_numbers hT).2
      ⟨torRegOrigin R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem R hT hlc)⟩,
    C.toChain.circle_local_trivial C.c_two_lt
      (R.torus_row_numbers hT).1 (R.torus_row_numbers hT).2
      ⟨torRegOrigin R, (Set.Finite.mem_toFinset _).mpr
        (torRegPackets_origin_mem R hT hlc)⟩,
    C.circleFiberBundle (R.torus_row_numbers hT).1
      (R.torus_row_numbers hT).2,
    C.marker_cutoff_and_coordinate_bounds⟩

theorem torRegChain_edp01 : type_of% C.toGaf02ChainE.edp01 :=
  C.toGaf02ChainE.edp01

theorem torus_regular_chain_zero_centres_and_zero_face_rows (hεr : εr < 1 / 2)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (torRegTorus R) 3) :
    (torRegPacketsZ R hT hlc Kf δ εr Λz oM).zero.centres = ∅ ∧
    type_of% (Gaf02ChainE.row_strong
      (P := torRegPacketsZ R hT hlc Kf δ εr Λz oM) C.toGaf02ChainE hεr) :=
  ⟨rfl, Gaf02ChainE.row_strong (P := torRegPacketsZ R hT hlc Kf δ εr Λz oM)
    C.toGaf02ChainE hεr⟩

end Rows

end DifferentialGeometry.Geometry.Collapse
