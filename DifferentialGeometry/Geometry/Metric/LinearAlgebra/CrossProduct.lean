module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry

theorem crossProduct_not_mem_span {a b : Fin 3 → ℝ}
    (hab : LinearIndependent ℝ ![a, b]) (x y : ℝ) :
    crossProduct a b ≠ x • a + y • b := by
  intro h
  have h1 : crossProduct a b ⬝ᵥ crossProduct a b = 0 := by
    have h' : crossProduct a b ⬝ᵥ crossProduct a b =
        crossProduct a b ⬝ᵥ (x • a + y • b) := by rw [← h]
    rw [h', dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm _ a,
      dotProduct_comm _ b, dot_self_cross, dot_cross_self]
    simp
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr hab) (dotProduct_self_eq_zero.mp h1)

end DifferentialGeometry.Geometry
