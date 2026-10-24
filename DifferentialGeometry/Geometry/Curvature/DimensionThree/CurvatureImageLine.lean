import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic
import Mathlib.Basic.Real.Basic
import DifferentialGeometry.Analysis.InnerProductSpace.CrossProduct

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

theorem crossProduct_contraction_kernel_eq_span
    {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    (crossProduct a).ker = Submodule.span ℝ {a} :=
  crossProduct_ker_eq_span ha

theorem crossProduct_contraction_kernel_finrank
    {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    Module.finrank ℝ (crossProduct a).ker = 1 :=
  crossProduct_ker_finrank ha

theorem crossProduct_contraction_range_eq_dotProduct_kernel
    {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    (crossProduct a).range = (dotProductLinearMap3 a).ker := by
  rw [crossProduct_range_eq_dotProduct_ker ha, dotProductLinearMap3_eq_dotProductBilin]

theorem crossProduct_contraction_range_finrank
    {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    Module.finrank ℝ (crossProduct a).range = 2 :=
  crossProduct_range_finrank ha

theorem dotProductLinearMap3_kernel_finrank
    {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    Module.finrank ℝ (dotProductLinearMap3 a).ker = 2 := by
  rw [dotProductLinearMap3_eq_dotProductBilin]
  exact dotProductBilin_ker_finrank ha

end DifferentialGeometry.Geometry.Curvature.DimensionThree
