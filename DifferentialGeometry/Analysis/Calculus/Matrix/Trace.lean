module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace Matrix

theorem trace_inv_mul_congruence {n : Type*} [Fintype n] [DecidableEq n]
    {J G G' : Matrix n n ℝ} (hJ : IsUnit J.det) (hG : IsUnit G.det) :
    Matrix.trace ((Jᵀ * G * J)⁻¹ * (Jᵀ * G' * J)) = Matrix.trace (G⁻¹ * G') := by
  have hJT : (Jᵀ)⁻¹ * Jᵀ = 1 := Matrix.nonsing_inv_mul _ (by
    simpa only [Matrix.det_transpose] using hJ)
  have hJ' : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv _ hJ
  have hJ'' : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul _ hJ
  have hG' : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hG
  have hleft : (J⁻¹ * G⁻¹ * (Jᵀ)⁻¹) * (Jᵀ * G * J) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Jᵀ)⁻¹ Jᵀ (G * J), hJT, Matrix.one_mul]
    rw [← Matrix.mul_assoc G⁻¹ G J, hG', Matrix.one_mul]
    rw [hJ'']
  have hinv : (Jᵀ * G * J)⁻¹ = J⁻¹ * G⁻¹ * (Jᵀ)⁻¹ :=
    Matrix.inv_eq_left_inv hleft
  have hmul : (Jᵀ * G * J)⁻¹ * (Jᵀ * G' * J) = (J⁻¹ * (G⁻¹ * G')) * J := by
    rw [hinv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Jᵀ)⁻¹ Jᵀ (G' * J), hJT, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_comm (J⁻¹ * (G⁻¹ * G')) J]
  rw [← Matrix.mul_assoc J J⁻¹ (G⁻¹ * G'), hJ', Matrix.one_mul]

end Matrix
