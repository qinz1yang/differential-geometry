module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleExamples
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleFamily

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

theorem torC1_hβ3 : torBetaC1 3 ≤ 3 / 20 := by simp [torBetaC1]

def torC1_circleFamily :
    CircleFamily 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor torPeriodsC1) (fun _ => (1 : ℝ)) (fun _ => one_pos)
      torBetaC1 :=
  torCircleFamily torPeriodsC1 (R := 1) (β := torBetaC1) one_pos
    (by simp [torBetaC1]) (by simp [torBetaC1])
    (by rw [torus_circle_periods_third_axis_eq_ten_millionth]; simp [torBetaC1])
    (by rw [torC1_planePeriod]; simp [torBetaC1]; norm_num)
    80000000 torC1 torus_circle_periods_second_axis_eq_eighty_million torC1_hβ3

theorem torC1_origin_centre :
    DifferentialGeometry.FlatTorus.torPi torPeriodsC1 (FlatTorus.torNode 1 0 0) ∈ torC1_circleFamily.centres :=
  ⟨(0, 0), ⟨by simp, by simp⟩, rfl⟩

theorem torC1_origin_cutoff :
    torC1_circleFamily.cutoff (DifferentialGeometry.FlatTorus.torPi torPeriodsC1 (FlatTorus.torNode 1 0 0))
      (DifferentialGeometry.FlatTorus.torPi torPeriodsC1 (FlatTorus.torNode 1 0 0)) = 1 :=
  torC1_circleFamily.plateau _ torC1_origin_centre _
    (mem_ball_self (by norm_num))

theorem torC1_stratum_two (p : DifferentialGeometry.FlatTorus.Tor torPeriodsC1) :
    p ∈ scaledSplittingStratum.{0, 0} (fun _ : DifferentialGeometry.FlatTorus.Tor torPeriodsC1 => (1 : ℝ))
      (fun _ => one_pos) torBetaC1 2 := by
  rw [torStratum_two_eq_univ torPeriodsC1 one_pos (β := torBetaC1)
    (by simp [torBetaC1]) (by simp [torBetaC1]; norm_num) torC1_hβ3
    (by rw [torus_circle_periods_third_axis_eq_ten_millionth]; simp [torBetaC1])
    (by rw [torC1_planePeriod]; simp [torBetaC1]; norm_num)]
  exact mem_univ p

end DifferentialGeometry.Geometry.Collapse
