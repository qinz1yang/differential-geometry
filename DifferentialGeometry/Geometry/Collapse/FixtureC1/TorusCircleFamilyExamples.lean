import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusCircleExamples
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusCircleFamily

set_option autoImplicit false

noncomputable section

open Set Function Metric DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torMS_FXC1

theorem torC1_hβ3_FXC1 : torBetaC1_FXC1 3 ≤ 3 / 20 := by simp [torBetaC1_FXC1]

def torC1_circleFamily_FXC1 :
    CircleFamily 𝓘(ℝ, E3) (Tor_FXC1 torPeriodsC1_FXC1) (fun _ => (1 : ℝ)) (fun _ => one_pos)
      torBetaC1_FXC1 :=
  torCircleFamily_FXC1 torPeriodsC1_FXC1 (R := 1) (β := torBetaC1_FXC1) one_pos
    (by simp [torBetaC1_FXC1]) (by simp [torBetaC1_FXC1])
    (by rw [torC1_L2_FXC1]; simp [torBetaC1_FXC1])
    (by rw [torC1_planePeriod_FXC1]; simp [torBetaC1_FXC1]; norm_num)
    80000000 torC1_L0_FXC1 torC1_L1_FXC1 torC1_hβ3_FXC1

theorem torC1_origin_centre_FXC1 :
    torPi_FXC1 torPeriodsC1_FXC1 (torNode_FXC1 1 0 0) ∈ torC1_circleFamily_FXC1.centres :=
  ⟨(0, 0), ⟨by simp, by simp⟩, rfl⟩

theorem torC1_origin_cutoff_FXC1 :
    torC1_circleFamily_FXC1.cutoff (torPi_FXC1 torPeriodsC1_FXC1 (torNode_FXC1 1 0 0))
      (torPi_FXC1 torPeriodsC1_FXC1 (torNode_FXC1 1 0 0)) = 1 :=
  torC1_circleFamily_FXC1.plateau _ torC1_origin_centre_FXC1 _
    (mem_ball_self (by norm_num))

theorem torC1_stratum_two_FXC1 (p : Tor_FXC1 torPeriodsC1_FXC1) :
    p ∈ scaledSplittingStratum.{0, 0} (fun _ : Tor_FXC1 torPeriodsC1_FXC1 => (1 : ℝ))
      (fun _ => one_pos) torBetaC1_FXC1 2 := by
  rw [torStratum_two_eq_univ_FXC1 torPeriodsC1_FXC1 one_pos (β := torBetaC1_FXC1)
    (by simp [torBetaC1_FXC1]) (by simp [torBetaC1_FXC1]; norm_num) torC1_hβ3_FXC1
    (by rw [torC1_L2_FXC1]; simp [torBetaC1_FXC1])
    (by rw [torC1_planePeriod_FXC1]; simp [torBetaC1_FXC1]; norm_num)]
  exact mem_univ p

end DifferentialGeometry.Geometry.Collapse
