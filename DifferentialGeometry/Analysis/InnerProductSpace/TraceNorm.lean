module

public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem abs_trace_le_finrank_mul_opNorm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →L[ℝ] V) :
    |LinearMap.trace ℝ V A.toLinearMap| ≤ (Module.finrank ℝ V : ℝ) * ‖A‖ := by
  classical
  let b := stdOrthonormalBasis ℝ V
  have htrace : LinearMap.trace ℝ V A.toLinearMap =
      ∑ i, inner ℝ (A (b i)) (b i) := by
    rw [LinearMap.trace_eq_sum_inner A.toLinearMap b]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  rw [htrace]
  calc
    |∑ i, inner ℝ (A (b i)) (b i)| ≤ ∑ i, |inner ℝ (A (b i)) (b i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ V), ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hbi : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
      calc
        |inner ℝ (A (b i)) (b i)| ≤ ‖A (b i)‖ * ‖b i‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖b i‖) * ‖b i‖ :=
          mul_le_mul_of_nonneg_right (A.le_opNorm (b i)) (norm_nonneg _)
        _ = ‖A‖ := by rw [hbi]; ring
    _ = (Module.finrank ℝ V : ℝ) * ‖A‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]

end DifferentialGeometry.Analysis.InnerProductSpace
