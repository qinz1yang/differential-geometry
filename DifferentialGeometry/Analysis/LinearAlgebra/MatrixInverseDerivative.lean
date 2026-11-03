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

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hasDerivWithinAt_matrix_inv
    {G GInv : ℝ → Matrix ι ι ℝ} {H : Matrix ι ι ℝ}
    {J : Set ℝ} {t : ℝ}
    (hG : HasDerivWithinAt G H J t)
    (hInv : G t * GInv t = 1) (hInv' : GInv t * G t = 1) :
    HasDerivWithinAt (fun s => (G s)⁻¹) (-(G t)⁻¹ * H * (G t)⁻¹) J t := by
  let u : (Matrix ι ι ℝ)ˣ := ⟨G t, GInv t, hInv, hInv'⟩
  have hinv : (G t)⁻¹ = GInv t := Matrix.inv_eq_left_inv hInv'
  have hF : HasFDerivAt (Ring.inverse : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) (GInv t) (GInv t))) (G t) := by
    simpa [u] using hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hderiv : HasDerivWithinAt (fun s => Ring.inverse (G s))
      (-(GInv t * H * GInv t)) J t := by
    refine (hF.comp_hasFDerivWithinAt t hG.hasFDerivWithinAt).hasDerivWithinAt.congr_deriv ?_
    change (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) (GInv t) (GInv t)))
      ((ContinuousLinearMap.toSpanSingleton ℝ H) 1) = -(GInv t * H * GInv t)
    rw [ContinuousLinearMap.toSpanSingleton_apply]
    simp [ContinuousLinearMap.mulLeftRight_apply]
  rw [← hinv] at hderiv
  have hfun : (fun s => (G s)⁻¹) = fun s => Ring.inverse (G s) := by
    funext s
    rw [Matrix.nonsing_inv_eq_ringInverse]
  simpa [hfun] using hderiv

end DifferentialGeometry.Analysis
