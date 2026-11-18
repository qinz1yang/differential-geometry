module

public import Mathlib.Data.Int.Star
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem Matrix.units_entries_of_zero_top_left (B : GL (Fin 2) ℤ)
    (h : (B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0) :
    ((B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 ∨ (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -1) ∧
      ((B : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 ∨ (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1) := by
  have hd := Int.isUnit_iff.mp (Matrix.isUnits_det_units B)
  rw [Matrix.det_fin_two, h, zero_mul, zero_sub] at hd
  rcases hd with hd | hd
  · have hm : (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -1 := by
      linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inr h2, Or.inl h1⟩
    · exact ⟨Or.inl h2, Or.inr h1⟩
  · have hm : (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h2, Or.inl h1⟩
    · exact ⟨Or.inr h2, Or.inr h1⟩

end DifferentialGeometry.Analysis
