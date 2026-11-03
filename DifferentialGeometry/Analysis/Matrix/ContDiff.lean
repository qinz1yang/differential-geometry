module

public import Mathlib.Tactic.Linter.Style
public import DifferentialGeometry.Analysis.Matrix.SmoothInverse

@[expose] public section

set_option autoImplicit false

open scoped ContDiff Matrix.Norms.Elementwise

namespace DifferentialGeometry
namespace Analysis

theorem contDiffOn_matrix_inv_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix n n ℝ} {s : Set X}
    (hA : ∀ i j : n, ContDiffOn ℝ ∞ (fun x => A x i j) s)
    (hdet : ∀ x ∈ s, (A x).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹) s := by
  change ContDiffOn ℝ ∞ (fun x (i : n) (j : n) => (A x)⁻¹ i j) s
  rw [contDiffOn_pi]
  intro i
  rw [contDiffOn_pi]
  intro j
  exact contDiffOn_matrix_inv_entry hA hdet i j

end Analysis
end DifferentialGeometry
