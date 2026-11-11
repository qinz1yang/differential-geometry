module

public import DifferentialGeometry.Geometry.Thurston.Models

@[expose] public section

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Geometry

theorem coordinateInner_hyp_self (p v : ModelCoordinates) :
    coordinateInner .hyperbolicProduct p v v =
      ((Real.exp (p 1))⁻¹ * v 0) ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp only [coordinateInner, coordinateCoframe, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.exp_neg]
  ring

theorem norm_le_mul_sqrt_coordinateInner_of_exp_le {Y : ℝ} (hY : 0 ≤ Y) {p : ModelCoordinates}
    (h : Real.exp (p 1) ≤ Y)
    (v : ModelCoordinates) :
    ‖v‖ ≤ (Y + 1) * Real.sqrt (coordinateInner .hyperbolicProduct p v v) := by
  have he := Real.exp_pos (p 1)
  have hQ : 0 ≤ coordinateInner .hyperbolicProduct p v v := by
    rw [coordinateInner_hyp_self]
    positivity
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Y + 1), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [coordinateInner_hyp_self]
  have h0 : v 0 = Real.exp (p 1) * ((Real.exp (p 1))⁻¹ * v 0) := by field_simp
  have h1 : v 0 ^ 2 ≤ (Y + 1) ^ 2 * ((Real.exp (p 1))⁻¹ * v 0) ^ 2 := by
    rw [h0, mul_pow]
    have : Real.exp (p 1) ^ 2 ≤ (Y + 1) ^ 2 := by nlinarith
    have hh : (Real.exp (p 1))⁻¹ * (Real.exp (p 1) * ((Real.exp (p 1))⁻¹ * v 0)) =
        (Real.exp (p 1))⁻¹ * v 0 := by field_simp
    rw [hh]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have h2 : (1 : ℝ) ≤ (Y + 1) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

end DifferentialGeometry.Geometry
