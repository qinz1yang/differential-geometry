module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace Matrix

variable {𝕜 : Type*} [Field 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

theorem inv_eq_mul_inv_mul_transpose_of_eq_transpose_mul_mul
    {G G' J K : Matrix n n 𝕜}
    (hG : G = J.transpose * G' * J) (hK : K * J = 1) :
    G⁻¹ = K * G'⁻¹ * K.transpose := by
  rw [hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    Matrix.inv_eq_left_inv hK, ← Matrix.mul_assoc]

end Matrix
