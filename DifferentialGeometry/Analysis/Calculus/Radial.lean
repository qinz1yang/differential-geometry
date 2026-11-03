module

public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry

private theorem norm_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ) (hf : f 0 = 0) (u : F) :
    ‖(f ‖u‖ / ‖u‖) • u‖ = |f ‖u‖| := by
  by_cases hu : u = 0
  · simp only [hu, norm_zero, hf, div_zero, zero_smul, abs_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg u),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

theorem continuous_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    Continuous (fun u : F => (f ‖u‖ / ‖u‖) • u) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hu : u = 0
  · subst u
    change Filter.Tendsto (fun u : F => (f ‖u‖ / ‖u‖) • u) (𝓝 0)
      (𝓝 ((f ‖(0 : F)‖ / ‖(0 : F)‖) • (0 : F)))
    rw [smul_zero]
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := (hf.comp (continuous_norm : Continuous (norm : F → ℝ))).abs.tendsto (0 : F)
    simpa only [Function.comp_def, dist_zero_right, norm_radial f hf0, norm_zero, hf0,
      abs_zero] using h
  · exact ((hf.continuousAt.comp continuous_norm.continuousAt).div
      continuous_norm.continuousAt (norm_ne_zero_iff.mpr hu)).smul continuous_id.continuousAt

theorem radial_inverse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → ℝ} (hf0 : f 0 = 0) (hfpos : ∀ r : ℝ, 0 < r → 0 < f r)
    (hgf : ∀ r : ℝ, g (f r) = r) (u : F) :
    (g ‖(f ‖u‖ / ‖u‖) • u‖ / ‖(f ‖u‖ / ‖u‖) • u‖) • ((f ‖u‖ / ‖u‖) • u) = u := by
  by_cases hu : u = 0
  · simp only [hu, smul_zero]
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hfr := hfpos ‖u‖ hr
  rw [norm_radial f hf0, abs_of_pos hfr, hgf, smul_smul]
  have hcancel : (‖u‖ / f ‖u‖) * (f ‖u‖ / ‖u‖) = 1 := by
    field_simp [hr.ne', hfr.ne']
  rw [hcancel, one_smul]

end DifferentialGeometry
