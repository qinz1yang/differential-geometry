module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

theorem transpose_mul_conj_inv_mul (P G : Matrix n n K) (hP : IsUnit P) :
    Pᵀ * (P * G * Pᵀ)⁻¹ * P = G⁻¹ := by
  classical
  have hPdet : IsUnit P.det := Matrix.isUnit_iff_isUnit_det _ |>.mp hP
  have hPtdet : IsUnit (Pᵀ).det := by rwa [Matrix.det_transpose]
  have hinv : (P * G * Pᵀ)⁻¹ = (Pᵀ)⁻¹ * (G⁻¹ * P⁻¹) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  rw [hinv]
  rw [show Pᵀ * ((Pᵀ)⁻¹ * (G⁻¹ * P⁻¹)) * P
        = (Pᵀ * (Pᵀ)⁻¹) * G⁻¹ * (P⁻¹ * P) by
    simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_nonsing_inv _ hPtdet, Matrix.nonsing_inv_mul _ hPdet,
    Matrix.one_mul, Matrix.mul_one]

end Matrix
