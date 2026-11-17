module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.EuclideanSpace

theorem proj_ne_zero {m : ℕ} (i : Fin m) :
    (_root_.EuclideanSpace.proj i : _root_.EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ≠ 0 := by
  intro h
  have := congrArg (fun L : _root_.EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ =>
    L (_root_.EuclideanSpace.single i 1)) h
  simp at this

end DifferentialGeometry.Analysis.EuclideanSpace
