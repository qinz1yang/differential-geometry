module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem norm_single_sub (a : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    ‖EuclideanSpace.single 0 a - v‖ = |a - v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  simp

end DifferentialGeometry.Analysis
