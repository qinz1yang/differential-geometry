module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem hasFDerivAt_const_add_mul_coord (a b : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) => b + a * w 0)
      (a • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) v :=
  (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt).const_mul
    a).const_add b

end DifferentialGeometry.Analysis
