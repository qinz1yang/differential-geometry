module

public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open Complex

namespace DifferentialGeometry.Geometry

theorem complex_linearMap_det (A : ℂ →ₗ[ℝ] ℂ) :
    A.det = (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem det_neg_conj_clm :
    LinearMap.det ((-(conjCLE : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 := by
  rw [complex_linearMap_det]
  simp

theorem injective_of_det_ne_zero {f : ℂ →L[ℝ] ℂ} (h : f.det ≠ 0) : Function.Injective f := by
  have hu : IsUnit (f : ℂ →ₗ[ℝ] ℂ) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  exact LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 hu)

theorem injective_of_det_pos {f : ℂ →L[ℝ] ℂ} (h : 0 < f.det) : Function.Injective f :=
  injective_of_det_ne_zero h.ne'

end DifferentialGeometry.Geometry

section

set_option autoImplicit false

namespace LinearMap

end LinearMap

end
