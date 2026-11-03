module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

@[expose] public section

open Filter

namespace DifferentialGeometry.Analysis.Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_two_smul_apply_of_hasFDerivAt
    {χ : E → ℝ} {u : E → F} {x : E}
    {dχ : E → E →L[ℝ] ℝ} {d2χ : E → E →L[ℝ] E →L[ℝ] ℝ}
    {du : E → E →L[ℝ] F} {d2u : E → E →L[ℝ] E →L[ℝ] F}
    (hχ : ∀ᶠ y in nhds x, HasFDerivAt χ (dχ y) y)
    (hdχ : ∀ᶠ y in nhds x, HasFDerivAt dχ (d2χ y) y)
    (hu : ∀ᶠ y in nhds x, HasFDerivAt u (du y) y)
    (hdu : ∀ᶠ y in nhds x, HasFDerivAt du (d2u y) y)
    (v w : E) :
    iteratedFDeriv ℝ 2 (fun y => χ y • u y) x ![v, w] =
      χ x • d2u x v w + dχ x v • du x w + dχ x w • du x v +
        d2χ x v w • u x := by
  have hχeq : fderiv ℝ χ =ᶠ[nhds x] dχ := by
    filter_upwards [hχ] with y hy
    exact hy.fderiv
  have hueq : fderiv ℝ u =ᶠ[nhds x] du := by
    filter_upwards [hu] with y hy
    exact hy.fderiv
  have hdχ_f : HasFDerivAt (fderiv ℝ χ) (d2χ x) x :=
    hχeq.hasFDerivAt_iff.mpr hdχ.self_of_nhds
  have hdu_f : HasFDerivAt (fderiv ℝ u) (d2u x) x :=
    hueq.hasFDerivAt_iff.mpr hdu.self_of_nhds
  have hd2χeq : fderiv ℝ (fderiv ℝ χ) x = d2χ x := by
    rw [hχeq.fderiv_eq, hdχ.self_of_nhds.fderiv]
  have hd2ueq : fderiv ℝ (fderiv ℝ u) x = d2u x := by
    rw [hueq.fderiv_eq, hdu.self_of_nhds.fderiv]
  have hderiv : fderiv ℝ (fun y => χ y • u y) =ᶠ[nhds x]
      fun y => χ y • fderiv ℝ u y + (fderiv ℝ χ y).smulRight (u y) := by
    filter_upwards [hχ, hu] with y hyχ hyu
    exact fderiv_smul hyχ.differentiableAt hyu.differentiableAt
  rw [iteratedFDeriv_two_apply, hderiv.fderiv_eq]
  have hsplit : (fun y => χ y • fderiv ℝ u y + (fderiv ℝ χ y).smulRight (u y)) =
      (fun y => χ y • fderiv ℝ u y) +
        (fun y => (fderiv ℝ χ y).smulRight (u y)) := rfl
  rw [hsplit, fderiv_add]
  · rw [show (fun y => χ y • fderiv ℝ u y) = χ • fderiv ℝ u from rfl,
      fderiv_smul (𝕜 := ℝ) (c := χ) (f := fderiv ℝ u) (x := x)
        hχ.self_of_nhds.differentiableAt hdu_f.differentiableAt]
    rw [show (fun y => (fderiv ℝ χ y).smulRight (u y)) =
        fun y => (ContinuousLinearMap.smulRightL ℝ E F) (fderiv ℝ χ y) (u y)
        from rfl,
      ContinuousLinearMap.fderiv_of_bilinear
        (ContinuousLinearMap.smulRightL ℝ E F) hdχ_f.differentiableAt
        hu.self_of_nhds.differentiableAt]
    simp only [add_apply, _root_.smul_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ContinuousLinearMap.comp_apply, hd2χeq, hd2ueq,
      hχ.self_of_nhds.fderiv, hu.self_of_nhds.fderiv]
    module
  · exact hχ.self_of_nhds.differentiableAt.smul hdu_f.differentiableAt
  · exact ((ContinuousLinearMap.smulRightL ℝ E F).hasFDerivAt_of_bilinear
      hdχ_f hu.self_of_nhds).differentiableAt

theorem iteratedFDeriv_two_smul_apply
    {χ : E → ℝ} {u : E → F} {x : E}
    (hχ : ContDiffAt ℝ 2 χ x) (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    iteratedFDeriv ℝ 2 (fun y => χ y • u y) x ![v, w] =
      χ x • iteratedFDeriv ℝ 2 u x ![v, w] +
        fderiv ℝ χ x v • fderiv ℝ u x w +
        fderiv ℝ χ x w • fderiv ℝ u x v +
        iteratedFDeriv ℝ 2 χ x ![v, w] • u x := by
  have hχe : ∀ᶠ y in nhds x, HasFDerivAt χ (fderiv ℝ χ y) y :=
    (hχ.eventually (by norm_num)).mono fun y hy =>
      (hy.differentiableAt (by norm_num)).hasFDerivAt
  have hχe2 : ∀ᶠ y in nhds x,
      HasFDerivAt (fderiv ℝ χ) (fderiv ℝ (fderiv ℝ χ) y) y :=
    (hχ.eventually (by norm_num)).mono fun y hy =>
      ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
  have hue : ∀ᶠ y in nhds x, HasFDerivAt u (fderiv ℝ u y) y :=
    (hu.eventually (by norm_num)).mono fun y hy =>
      (hy.differentiableAt (by norm_num)).hasFDerivAt
  have hue2 : ∀ᶠ y in nhds x,
      HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) y) y :=
    (hu.eventually (by norm_num)).mono fun y hy =>
      ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
  have h := iteratedFDeriv_two_smul_apply_of_hasFDerivAt (χ := χ) (u := u) (x := x)
    (dχ := fderiv ℝ χ) (d2χ := fderiv ℝ (fderiv ℝ χ))
    (du := fderiv ℝ u) (d2u := fderiv ℝ (fderiv ℝ u))
    hχe hχe2 hue hue2 v w
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

end DifferentialGeometry.Analysis.Calculus
