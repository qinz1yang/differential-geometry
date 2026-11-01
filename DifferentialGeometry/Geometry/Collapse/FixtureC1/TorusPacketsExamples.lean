import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusCircleFamilyExamples
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusPackets

set_option autoImplicit false

noncomputable section

open Set Function Metric DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torMS

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

def torC1_packets
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (Tor torPeriodsC1) 3) :
    ChartPacketsWithZeroSublevelTypes (Tor torPeriodsC1) (torMetric torPeriodsC1)
      (torMS_hmetric torPeriodsC1) (fun _ => (1 : ℝ)) (fun _ => one_pos) 0
      torBetaC1 1 0 0 0 0 (1 / 1000) (1 / 1000) 0 0 0 0 0 0 0 (1 / 10) 0 0 0 0 0 0 0 0 oM :=
  torusChartFamilyWithZeroSublevelTypes torPeriodsC1 (R := 1) (β := torBetaC1) one_pos
    (by simp [torBetaC1]) (by simp [torBetaC1])
    (by rw [torus_circle_periods_third_axis_eq_ten_millionth]; simp [torBetaC1])
    (by rw [torC1_planePeriod]; simp [torBetaC1]; norm_num)
    80000000 torC1 torus_circle_periods_second_axis_eq_eighty_million torC1_hβ3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) oM

variable (oM : ManifoldOrientation 𝓘(ℝ, E3) (Tor torPeriodsC1) 3)

theorem torC1_packets_circle_nonempty : (torC1_packets oM).circle.centres.Nonempty :=
  by
    apply Set.Nonempty.image
    exact ⟨(0, 0), ⟨by simp, by simp⟩⟩

theorem torC1_packets_others_empty :
    (torC1_packets oM).slim.centres = ∅ ∧ (torC1_packets oM).edge.centres = ∅ ∧
      (torC1_packets oM).zero.centres = ∅ :=
  ⟨rfl, rfl, rfl⟩

end DifferentialGeometry.Geometry.Collapse
