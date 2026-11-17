module

public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Matrix

open scoped BigOperators

theorem trace_mul_self_eq_sum_sq_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Matrix.trace (A * A) = ∑ i : n, hA.eigenvalues i ^ 2 := by
  classical
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hU
  set D : Matrix n n ℝ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) with hD
  have hUs : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * D * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [hU, hD]
  calc Matrix.trace (A * A)
      = Matrix.trace ((U * D * star U) * (U * D * star U)) := by rw [← hspec]
    _ = Matrix.trace (U * (D * D) * star U) := by
        congr 1
        simp only [mul_assoc]
        rw [← mul_assoc (star U) U, hUs, one_mul]
    _ = Matrix.trace (D * D * (star U * U)) := by
        rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
    _ = Matrix.trace (D * D) := by rw [hUs, mul_one]
    _ = ∑ i : n, hA.eigenvalues i ^ 2 := by
        rw [hD, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [sq]

theorem sum_mul_self_eq_sum_sq_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∑ p : n, ∑ q : n, A p q * A p q = ∑ i : n, hA.eigenvalues i ^ 2 := by
  have hsymm : ∀ p q : n, A q p = A p q := by
    intro p q
    have h := congrFun (congrFun hA q) p
    simpa [Matrix.conjTranspose_apply] using h.symm
  have htr : Matrix.trace (A * A) = ∑ p : n, ∑ q : n, A p q * A p q := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hsymm p q]
  rw [← htr, trace_mul_self_eq_sum_sq_eigenvalues hA]

end DifferentialGeometry.Analysis.Matrix
