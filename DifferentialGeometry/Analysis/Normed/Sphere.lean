module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis

theorem norm_smul_of_mem_unitSphere
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • (z : EuclideanSpace ℝ (Fin 3))‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z, mul_one]

end DifferentialGeometry.Analysis
