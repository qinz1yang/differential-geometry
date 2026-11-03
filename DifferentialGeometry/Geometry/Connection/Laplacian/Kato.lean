module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

theorem abs_sum_inner_le_sqrt_finrank_mul
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (D : Fin (Module.finrank ℝ V) → V) (s : V) :
    |∑ i, inner ℝ (D i) s| ≤
      Real.sqrt (Module.finrank ℝ V) * Real.sqrt (∑ i, ‖D i‖ ^ 2) * ‖s‖ := by
  classical
  let n := Module.finrank ℝ V
  have hsum : (∑ i : Fin n, inner ℝ (D i) s) = inner ℝ (∑ i : Fin n, D i) s := by
    rw [sum_inner]
  have hinner : |inner ℝ (∑ i : Fin n, D i) s| ≤ ‖∑ i : Fin n, D i‖ * ‖s‖ :=
    abs_real_inner_le_norm _ _
  have hnorm : ‖∑ i : Fin n, D i‖ ≤ ∑ i : Fin n, ‖D i‖ := norm_sum_le _ _
  have hcs : (∑ i : Fin n, ‖D i‖) ≤
      Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, ‖D i‖ ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => ‖D i‖)
    have h1 : (∑ _i : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by
      simp
    rw [h1] at h
    simpa using h
  calc
    |∑ i : Fin n, inner ℝ (D i) s|
        = |inner ℝ (∑ i : Fin n, D i) s| := by rw [hsum]
    _ ≤ ‖∑ i : Fin n, D i‖ * ‖s‖ := hinner
    _ ≤ (∑ i : Fin n, ‖D i‖) * ‖s‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ (Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, ‖D i‖ ^ 2)) * ‖s‖ :=
      mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
    _ = Real.sqrt (Module.finrank ℝ V) * Real.sqrt (∑ i, ‖D i‖ ^ 2) * ‖s‖ := by
      simp [n, mul_assoc]

end Connection
end Geometry
end DifferentialGeometry
