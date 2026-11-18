module

public import DifferentialGeometry.Geometry.Fibration.BlockBudgets
public import DifferentialGeometry.Geometry.Fibration.FirstGraphKernel
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Bump

theorem fderiv_circleBump_eq_zero {v : ℝ²} (hv : ‖v‖ ≤ 8) :
    fderiv ℝ (circleCutoffBump : ℝ² → ℝ) v = 0 := by
  have hcont : Continuous (fderiv ℝ (circleCutoffBump : ℝ² → ℝ)) :=
    (circleCutoffBump.contDiff (n := 1)).continuous_fderiv (by simp)
  have hclosed : IsClosed {v : ℝ² | fderiv ℝ (circleCutoffBump : ℝ² → ℝ) v = 0} :=
    isClosed_eq hcont continuous_const
  have hball : ball (0 : ℝ²) 8 ⊆ {v : ℝ² | fderiv ℝ (circleCutoffBump : ℝ² → ℝ) v = 0} := by
    intro y hy
    have hev : (circleCutoffBump : ℝ² → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact circleCutoffBump.one_of_mem_closedBall (ball_subset_closedBall hz)
    change fderiv ℝ (circleCutoffBump : ℝ² → ℝ) y = 0
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hcl : closedBall (0 : ℝ²) 8 ⊆
      {v : ℝ² | fderiv ℝ (circleCutoffBump : ℝ² → ℝ) v = 0} := by
    rw [← closure_ball (0 : ℝ²) (by norm_num : (8 : ℝ) ≠ 0)]
    exact closure_minimal hball hclosed
  exact hcl (mem_closedBall_zero_iff.mpr hv)

end Bump

end DifferentialGeometry.Geometry.Collapse
