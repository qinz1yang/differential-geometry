module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry
namespace Analysis

theorem norm_basis_bilinear_le
    {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) (Γ : ι → ι → ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΓ : ∀ i j k, |Γ i j k| ≤ C) (u v : V) :
    ‖∑ k, (∑ i, ∑ j, Γ i j k * b.coord i u * b.coord j v) • b k‖ ≤
      C * (∑ i, ‖(b.coord i).toContinuousLinearMap‖) ^ 2 *
        (∑ k, ‖b k‖) * ‖u‖ * ‖v‖ := by
  classical
  let c := fun i => ‖(b.coord i).toContinuousLinearMap‖
  have hc (i) (w : V) : ‖b.coord i w‖ ≤ c i * ‖w‖ :=
    ((b.coord i).toContinuousLinearMap).le_opNorm w
  have hterm (i j k) : ‖Γ i j k * b.coord i u * b.coord j v‖ ≤
      C * (c i * ‖u‖) * (c j * ‖v‖) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul
      (mul_le_mul (by simpa only [Real.norm_eq_abs] using hΓ i j k) (hc i u)
        (norm_nonneg _) hC)
      (hc j v) (norm_nonneg _)
      (mul_nonneg hC (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  calc
    ‖∑ k, (∑ i, ∑ j, Γ i j k * b.coord i u * b.coord j v) • b k‖ ≤
        ∑ k, (∑ i, ∑ j, C * (c i * ‖u‖) * (c j * ‖v‖)) * ‖b k‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm i j k)
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, pow_two]
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      dsimp only [c]
      ring

end Analysis
end DifferentialGeometry

end
