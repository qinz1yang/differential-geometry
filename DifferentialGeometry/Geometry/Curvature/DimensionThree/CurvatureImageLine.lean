module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.CrossProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open scoped Matrix

def dotProductLinearMap3 (a : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun x => a ⬝ᵥ x
    map_add' := by
      intro x y
      exact dotProduct_add a x y
    map_smul' := by
      intro c x
      exact dotProduct_smul c a x }

theorem dotProductLinearMap3_eq_dotProductBilin (a : Fin 3 → ℝ) :
    dotProductLinearMap3 a = dotProductBilin ℝ ℝ a :=
  LinearMap.ext fun _ => rfl

theorem crossProduct_contraction_range_eq_dotProduct_kernel
    {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    (crossProduct a).range = (dotProductLinearMap3 a).ker := by
  rw [crossProduct_range_eq_dotProduct_ker ha, dotProductLinearMap3_eq_dotProductBilin]

theorem dotProductLinearMap3_kernel_finrank
    {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    Module.finrank ℝ (dotProductLinearMap3 a).ker = 2 := by
  rw [dotProductLinearMap3_eq_dotProductBilin]
  exact dotProductBilin_ker_finrank ha

end DifferentialGeometry.Geometry.Curvature.DimensionThree
