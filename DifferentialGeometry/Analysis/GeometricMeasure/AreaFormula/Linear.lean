/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Function.Jacobian
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Basic

@[expose] public section

open Function MeasureTheory Module Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

noncomputable def areaJacobian
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (y : E) : ℝ :=
  (fderiv ℝ f y).normDet

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
