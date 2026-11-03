module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix.Norms.Operator

namespace DifferentialGeometry.Analysis
namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

protected theorem hasDerivWithinAt_inv
    {A B : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {J : Set ℝ} {t : ℝ}
    (hAB : ∀ r, A r * B r = 1) (hBA : ∀ r, B r * A r = 1)
    (hA : HasDerivWithinAt A A' J t) :
    HasDerivWithinAt B (-(B t * A' * B t)) J t := by
  let u : (Matrix ι ι ℝ)ˣ := ⟨A t, B t, hAB t, hBA t⟩
  have hB : ∀ r, Ring.inverse (A r) = B r := by
    intro r
    rw [← Matrix.nonsing_inv_eq_ringInverse]
    exact Matrix.inv_eq_left_inv (hBA r)
  have hF : HasFDerivAt (Ring.inverse : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) (B t) (B t))) (A t) := by
    simpa [u] using hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hderiv : HasDerivWithinAt (fun r => Ring.inverse (A r))
      (-(B t * A' * B t)) J t := by
    refine (hF.comp_hasFDerivWithinAt t hA.hasFDerivWithinAt).hasDerivWithinAt.congr_deriv ?_
    change (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) (B t) (B t)))
      ((ContinuousLinearMap.toSpanSingleton ℝ A') 1) = -(B t * A' * B t)
    rw [ContinuousLinearMap.toSpanSingleton_apply]
    simp [ContinuousLinearMap.mulLeftRight_apply]
  simpa [Function.comp_def, hB] using hderiv

theorem transpose_eq_of_mul_eq_one
    {A B : Matrix ι ι ℝ} (hBA : B * A = 1)
    (hA : Matrix.transpose A = A) :
    Matrix.transpose B = B := by
  have hB : B = A⁻¹ := (Matrix.inv_eq_left_inv hBA).symm
  calc
    Matrix.transpose B = Matrix.transpose (A⁻¹) := by rw [hB]
    _ = (Matrix.transpose A)⁻¹ := Matrix.transpose_nonsing_inv A
    _ = A⁻¹ := by rw [hA]
    _ = B := Matrix.inv_eq_left_inv hBA

omit [DecidableEq ι] in
theorem neg_mul_neg_two_mul_apply_eq_sum_of_symm
    {B : Matrix ι ι ℝ} (hsymm : ∀ a c : ι, B a c = B c a)
    (R : ι → ι → ℝ) (i j : ι) :
    (-(B * Matrix.of (fun a c => -2 * R a c) * B)) i j =
      2 * ∑ a : ι, ∑ c : ι, B i a * B j c * R a c := by
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
  calc
    -∑ c, (∑ a, B i a * (-2 * R a c)) * B c j
        = ∑ c, ∑ a, 2 * (B i a * R a c * B c j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
    _ = 2 * ∑ a : ι, ∑ c : ι, B i a * B j c * R a c := by
          rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hsymm c j]
          ring

theorem neg_mul_neg_two_mul_apply_eq_sum
    {A B : Matrix ι ι ℝ} (hBA : B * A = 1)
    (hAt : Matrix.transpose A = A) (R : ι → ι → ℝ) (i j : ι) :
    (-(B * Matrix.of (fun a c => -2 * R a c) * B)) i j =
      2 * ∑ a : ι, ∑ c : ι, B i a * B j c * R a c := by
  have hBsymm : Matrix.transpose B = B := transpose_eq_of_mul_eq_one hBA hAt
  have hsymm : ∀ a c : ι, B a c = B c a := by
    intro a c
    have h := congrFun (congrFun hBsymm a) c
    simpa [Matrix.transpose_apply] using h.symm
  exact neg_mul_neg_two_mul_apply_eq_sum_of_symm hsymm R i j

end Matrix
end DifferentialGeometry.Analysis
