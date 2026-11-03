module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace DifferentialGeometry

theorem norm_matrixInv_sub_le_of_norm_fderiv_le {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix n n ℝ} {x y : E} {R L : ℝ}
    (hR : 0 ≤ R) (hy : y ∈ Metric.closedBall x R)
    (hdiff : ∀ z ∈ Metric.closedBall x R, ∀ i j,
      DifferentiableAt ℝ (fun w => (A w)⁻¹ i j) z)
    (hL : ∀ z ∈ Metric.closedBall x R, ∀ i j,
      ‖fderiv ℝ (fun w => (A w)⁻¹ i j) z‖ ≤ L) :
    ∀ i j, |(A y)⁻¹ i j - (A x)⁻¹ i j| ≤ L * ‖y - x‖ := by
  intro i j
  let f : E → ℝ := fun z => (A z)⁻¹ i j
  have hxball : x ∈ Metric.closedBall x R := Metric.mem_closedBall_self hR
  have hseg : segment ℝ x y ⊆ Metric.closedBall x R :=
    (convex_closedBall x R).segment_subset hxball hy
  have hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z := by
    intro z hz
    exact hdiff z (hseg hz) i j
  have hmvt := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    hf (fun z hz => hL z (hseg hz) i j)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [f, Real.norm_eq_abs] using hmvt

end DifferentialGeometry
