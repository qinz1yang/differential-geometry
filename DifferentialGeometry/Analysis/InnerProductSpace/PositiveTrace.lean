module

public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

noncomputable section

namespace LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem trace_nonneg_of_inner_apply_self_nonneg
    (A : V →ₗ[ℝ] V) (hA : ∀ v, 0 ≤ inner ℝ (A v) v) :
    0 ≤ LinearMap.trace ℝ V A := by
  classical
  rw [LinearMap.trace_eq_sum_inner A (stdOrthonormalBasis ℝ V)]
  exact Finset.sum_nonneg fun i _ => by
    simpa [real_inner_comm] using hA (stdOrthonormalBasis ℝ V i)

end LinearMap

end
