import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusPacketsC14Z
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusCircleAdapted
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusCircleFamilyExamples

set_option autoImplicit false

noncomputable section

open Set Function Metric DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torMS_FXC1

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

def torC1_packets_FXC1
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (Tor_FXC1 torPeriodsC1_FXC1) 3) :
    LocalChartPacketsC14Z (Tor_FXC1 torPeriodsC1_FXC1) (torMetric_FXC1 torPeriodsC1_FXC1)
      (torMS_hmetric_FXC1 torPeriodsC1_FXC1) (fun _ => (1 : ℝ)) (fun _ => one_pos) 0
      torBetaC1_FXC1 1 0 0 0 0 (1 / 1000) (1 / 1000) 0 0 0 0 0 0 0 (1 / 10) 0 0 0 0 0 0 0 0 oM :=
  torPacketsC14Z_FXC1 torPeriodsC1_FXC1 (R := 1) (β := torBetaC1_FXC1) one_pos
    (by simp [torBetaC1_FXC1]) (by simp [torBetaC1_FXC1])
    (by rw [torC1_L2_FXC1]; simp [torBetaC1_FXC1])
    (by rw [torC1_planePeriod_FXC1]; simp [torBetaC1_FXC1]; norm_num)
    80000000 torC1_L0_FXC1 torC1_L1_FXC1 torC1_hβ3_FXC1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) oM

variable (oM : ManifoldOrientation 𝓘(ℝ, E3) (Tor_FXC1 torPeriodsC1_FXC1) 3)

theorem torC1_packets_circle_nonempty_FXC1 : (torC1_packets_FXC1 oM).circle.centres.Nonempty :=
  by
    apply Set.Nonempty.image
    exact ⟨(0, 0), ⟨by simp, by simp⟩⟩

theorem torC1_packets_others_empty_FXC1 :
    (torC1_packets_FXC1 oM).slim.centres = ∅ ∧ (torC1_packets_FXC1 oM).edge.centres = ∅ ∧
      (torC1_packets_FXC1 oM).zero.centres = ∅ :=
  ⟨rfl, rfl, rfl⟩

end DifferentialGeometry.Geometry.Collapse
