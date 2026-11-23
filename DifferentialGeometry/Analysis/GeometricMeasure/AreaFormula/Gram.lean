/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Multiplicity

@[expose] public section

section

open Module
open MeasureTheory Set

namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

private theorem normDet_real_domain
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : ℝ →ₗ[ℝ] F) :
    L.normDet = ‖L 1‖ := by
  have hsquare : L.normDet ^ 2 = ‖L 1‖ ^ 2 := by
    calc
      L.normDet ^ 2 =
          (Matrix.gram ℝ (L <| OrthonormalBasis.singleton (Fin 1) ℝ ·)).det := by
        simpa using LinearMap.normDet_sq_eq_det_gram L
          (OrthonormalBasis.singleton (Fin 1) ℝ)
      _ = ‖L 1‖ ^ 2 := by
        rw [Matrix.det_fin_one]
        simp [Matrix.gram]
  nlinarith [L.normDet_nonneg, norm_nonneg (L 1)]

theorem areaJacobian_curve_eq_norm_fderiv_one
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : ℝ → F) (t : ℝ) :
    areaJacobian f t = ‖fderiv ℝ f t 1‖ := by
  rw [areaJacobian]
  exact normDet_real_domain (fderiv ℝ f t).toLinearMap

theorem areaJacobian_curve_eq_norm_deriv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : ℝ → F) (t : ℝ) :
    areaJacobian f t = ‖deriv f t‖ := by
  simpa only [fderiv_apply_one_eq_deriv] using
    areaJacobian_curve_eq_norm_fderiv_one f t

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
end

open Module

namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

theorem areaJacobian_eq_sqrt_det_gram
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (y : E)
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) :
    areaJacobian f y =
      Real.sqrt ((Matrix.gram ℝ (fderiv ℝ f y <| b ·)).det) := by
  have hsq : areaJacobian f y ^ 2 =
      (Matrix.gram ℝ (fderiv ℝ f y <| b ·)).det := by
    rw [areaJacobian]
    simpa using LinearMap.normDet_sq_eq_det_gram (fderiv ℝ f y).toLinearMap b
  rw [← hsq]
  exact (Real.sqrt_sq (fderiv ℝ f y).normDet_nonneg).symm

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
