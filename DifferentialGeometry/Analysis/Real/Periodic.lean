module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem periodic_int_of_add_one {f : ℝ → ℝ} (h : ∀ x, f (x + 1) = f x) (x : ℝ) (n : ℤ) :
    f (x + n) = f x := by
  have hp : Function.Periodic f 1 := h
  simpa using hp.int_mul n x

end DifferentialGeometry.Analysis
