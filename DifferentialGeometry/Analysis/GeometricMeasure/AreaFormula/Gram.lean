/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Curve

@[expose] public section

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
