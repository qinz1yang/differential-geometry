module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Real

theorem one_sub_sq_pos_of_mem_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < 1 - t ^ 2 := by
  nlinarith

end DifferentialGeometry.Analysis.Real
