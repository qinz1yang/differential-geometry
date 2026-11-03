module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

@[expose] public section

noncomputable section

open Matrix Real
open scoped MatrixOrder RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis

private theorem posDefSqrt_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A) x‖ ^ 2 =
      inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x) := by
  let S : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A)
  have hsq : S (S x) = Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x := by
    change Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A) x) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hSself : IsSelfAdjoint S := by
    change IsSelfAdjoint
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A))
    rw [IsSelfAdjoint, ← map_star, (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq]
  calc
    ‖S x‖ ^ 2 = inner ℝ (S x) (S x) := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ x (S (S x)) := hSself.isSymmetric x (S x)
    _ = inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x) := by
      rw [hsq]

theorem norm_posDefSqrt_le_of_quadratic_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x : EuclideanSpace ℝ n,
      inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x) ≤ a * ‖x‖ ^ 2) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A)‖ ≤ Real.sqrt a := by
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg a) fun x => by
    rw [← sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg a) (norm_nonneg _))]
    calc
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A) x‖ ^ 2 =
          inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x) :=
        posDefSqrt_norm_sq hA x
      _ ≤ a * ‖x‖ ^ 2 := h x
      _ = (Real.sqrt a * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha]

theorem norm_posDefSqrt_inv_le_of_quadratic_lower {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {a : ℝ} (ha : 0 < a)
    (h : ∀ x : EuclideanSpace ℝ n,
      a * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x)) :
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A)).inverse‖ ≤
      (Real.sqrt a)⁻¹ := by
  let S : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A)
  let U : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt A)⁻¹
  have hSpos : (CFC.sqrt A).PosDef := hA.isStrictlyPositive.sqrt.posDef
  have hdet : IsUnit (CFC.sqrt A).det :=
    (Matrix.isUnit_iff_isUnit_det (CFC.sqrt A)).mp hSpos.isUnit
  have hleft : S ∘L U = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    change S (U x) = x
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul, Matrix.mul_nonsing_inv (CFC.sqrt A) hdet]
    simp
  have hright : U ∘L S = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    change U (S x) = x
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul, Matrix.nonsing_inv_mul (CFC.sqrt A) hdet]
    simp
  have hinv : S.inverse = U := ContinuousLinearMap.inverse_eq hleft hright
  have hpoint : ∀ x : EuclideanSpace ℝ n, Real.sqrt a * ‖x‖ ≤ ‖S x‖ := by
    intro x
    have hsq : a * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2 := by
      simpa only [S] using (h x).trans (posDefSqrt_norm_sq hA x).ge
    calc
      Real.sqrt a * ‖x‖ = Real.sqrt (a * ‖x‖ ^ 2) := by
        rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg x)]
      _ ≤ Real.sqrt (‖S x‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖S x‖ := Real.sqrt_sq (norm_nonneg _)
  exact ContinuousLinearMap.opNorm_le_bound _
    (inv_nonneg.mpr (Real.sqrt_nonneg a)) fun y => by
    have hSU : S (S.inverse y) = y := by
      rw [hinv]
      exact congrArg (fun T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n => T y)
        hleft |>.trans (by simp)
    have hlow : Real.sqrt a * ‖S.inverse y‖ ≤ ‖y‖ := by
      simpa only [hSU] using hpoint (S.inverse y)
    calc
      ‖S.inverse y‖ =
          (Real.sqrt a)⁻¹ * (Real.sqrt a * ‖S.inverse y‖) := by
        field_simp [(Real.sqrt_pos.2 ha).ne']
      _ ≤ (Real.sqrt a)⁻¹ * ‖y‖ :=
        mul_le_mul_of_nonneg_left hlow
          (inv_nonneg.mpr (Real.sqrt_nonneg a))

end Analysis
end DifferentialGeometry
