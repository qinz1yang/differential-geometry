module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleFamilyExamples
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusChartFamily

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

def torusCircleOnlyChartFamily
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor torPeriodsC1) 3) :
    LocalChartFamilyWithZeroSublevelTypes (DifferentialGeometry.FlatTorus.Tor torPeriodsC1) (DifferentialGeometry.FlatTorus.torMetric torPeriodsC1)
      (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist torPeriodsC1) (fun _ => (1 : ℝ)) (fun _ => one_pos) 0
      torBetaC1 1 0 0 0 0 (1 / 1000) (1 / 1000) 0 0 0 0 0 0 0 (1 / 10) 0 0 0 0 0 0 0 0 oM :=
  torusChartFamilyWithZeroSublevelTypes torPeriodsC1 (R := 1) (β := torBetaC1) one_pos
    (by simp [torBetaC1]) (by simp [torBetaC1])
    (by rw [torus_circle_periods_third_axis_eq_ten_millionth]; simp [torBetaC1])
    (by rw [torC1_planePeriod]; simp [torBetaC1]; norm_num)
    80000000 torC1 torus_circle_periods_second_axis_eq_eighty_million torC1_hβ3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) oM

variable (oM : ManifoldOrientation 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor torPeriodsC1) 3)

theorem torusCircleOnlyChartFamily_circle_centres_nonempty : (torusCircleOnlyChartFamily oM).circle.centres.Nonempty :=
  by
    apply Set.Nonempty.image
    exact ⟨(0, 0), ⟨by simp, by simp⟩⟩

theorem torusCircleOnlyChartFamily_slim_edge_zero_centres_empty :
    (torusCircleOnlyChartFamily oM).slim.centres = ∅ ∧ (torusCircleOnlyChartFamily oM).edge.centres = ∅ ∧
      (torusCircleOnlyChartFamily oM).zero.centres = ∅ :=
  ⟨rfl, rfl, rfl⟩

end DifferentialGeometry.Geometry.Collapse
