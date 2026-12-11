module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Affine.Crystallographic

theorem sum_eq_zero_of_orthogonal_of_trace_sum_eq_zero
    {m : Type*} [Fintype m] [DecidableEq m] (K : Type*) [Group K] [Fintype K]
    (rho : K →* Matrix m m ℝ)
    (ho : ∀ g, (rho g).transpose * rho g = 1)
    (ht : (∑ g : K, (rho g).trace) = 0) :
    (∑ g : K, rho g) = 0 := by
  classical
  let S : Matrix m m ℝ := ∑ g : K, rho g
  have hleft (g : K) : (rho g).transpose * S = S := by
    have hi : (rho g).transpose = rho g⁻¹ :=
      Matrix.left_inv_eq_left_inv (ho g) (by rw [← map_mul, inv_mul_cancel, map_one])
    rw [hi]
    change rho g⁻¹ * (∑ h : K, rho h) = _
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (by intro h; rfl)
  have hS : S.transpose * S = (Fintype.card K : ℝ) • S := by
    change (∑ g : K, rho g).transpose * S = _
    rw [Matrix.transpose_sum, Finset.sum_mul]
    simp_rw [hleft]
    simp only [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have htr : S.trace = 0 := by rw [Matrix.trace_sum]; exact ht
  have hg : (S.conjTranspose * S).trace = 0 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS, Matrix.trace_smul, htr, smul_zero]
  change S = 0
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hg

end DifferentialGeometry.Geometry.Affine.Crystallographic
