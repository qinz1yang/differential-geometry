module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace Matrix

theorem transpose_mul_self_eq_inv_of_mul_transpose_mul_eq_one
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {G A : Matrix n n 𝕜} (h : A * G * A.transpose = 1) :
    A.transpose * A = G⁻¹ := by
  have h1 : A.transpose * A * G = 1 := by
    simpa [Matrix.mul_assoc] using (mul_eq_one_comm.mp h)
  have h2 : G * (A.transpose * A) = 1 := mul_eq_one_comm.mp h1
  exact (Matrix.inv_eq_right_inv h2).symm

end Matrix
