module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

set_option autoImplicit false

namespace Matrix

theorem mul_self_eq_trace_smul_sub_det_smul_one {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem smul_pow_eq_of_trace_eq_add_of_mul_eq_one {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) {u v : R} (huv : u * v = 1) (htr : M.trace = u + v)
    (hdet : M.det = 1) (n : ℕ) :
    (u - v) • M ^ (n + 1) = (u ^ (n + 1) - v ^ (n + 1)) • M - (u ^ n - v ^ n) • 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : (u ^ (n + 1) - v ^ (n + 1)) * (u + v) - (u ^ n - v ^ n) =
        u ^ (n + 1 + 1) - v ^ (n + 1 + 1) := by
      linear_combination (u ^ n - v ^ n) * huv
    rw [pow_succ M (n + 1), ← smul_mul_assoc, ih, sub_mul, smul_mul_assoc, smul_mul_assoc,
      one_mul, mul_self_eq_trace_smul_sub_det_smul_one, htr, hdet, ← hc]
    simp only [smul_sub, smul_smul, sub_smul, one_smul]
    abel

end Matrix
