module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Multilinear.Coordinates.PartialDerivative

public section

section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Calculus.PartialDerivative



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

section PartialDerivAlgebra

variable {i : Fin (Module.finrank ℝ E)} {y : E}

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_add (u v : E → ℝ)
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y => u y + v y) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i v y := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  rw [fderiv_fun_add hu hv]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_sub (u v : E → ℝ)
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y => u y - v y) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y - DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i v y := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  rw [fderiv_fun_sub hu hv]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_smul (c u : E → ℝ)
    (hc : DifferentiableAt ℝ c y) (hu : DifferentiableAt ℝ u y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y => c y • u y) y =
      c y • DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i c y • u y := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  rw [fderiv_fun_smul hc hu]
  simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_const_smul (c : ℝ) (u : E → ℝ)
    (hu : DifferentiableAt ℝ u y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y => c • u y) y =
      c • DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  rw [fderiv_fun_const_smul hu c]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_const_mul (c : ℝ) (u : E → ℝ)
    (hu : DifferentiableAt ℝ u y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y => c * u y) y =
      c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  rw [fderiv_const_mul hu c]
  simp [smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_mul (u v : E → ℝ)
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y => u y * v y) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y * v y + u y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i v y := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  rw [fderiv_fun_mul hu hv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_sum {ι : Type*} (s : Finset ι) (A : ι → E → ℝ)
    (hA : ∀ k ∈ s, DifferentiableAt ℝ (A k) y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y => ∑ k ∈ s, A k y) y =
      ∑ k ∈ s, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (A k) y := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  rw [fderiv_fun_sum hA]
  rw [sum_apply]

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma partialDeriv_const (c : ℝ) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun _ : E => c) y = 0 := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  rw [show (fun _ : E => c) = Function.const E c from rfl, fderiv_const]
  rfl

end PartialDerivAlgebra



end DifferentialGeometry.Analysis.Calculus.PartialDerivative
