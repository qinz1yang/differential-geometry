module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.RingTheory.Complex
public import DifferentialGeometry.Analysis.Integration.Measure.LipschitzChangeOfVariables
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential

@[expose] public section

set_option autoImplicit false
noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem diskMapPartial_comp_hasDerivAt_aux {U : ℂ → M} {φ : ℂ → ℂ} {a z : ℂ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (φ z)) (hφ : HasDerivAt φ a z) (v : ℂ) :
    diskMapPartial (E := E) (U ∘ φ) z v = diskMapPartial (E := E) U (φ z) (a * v) := by
  unfold diskMapPartial
  rw [mfderiv_comp z hU hφ.complexToReal_fderiv.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, hφ.complexToReal_fderiv.fderiv]
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem quadratic_sum_complex_mul_aux (B : E →L[ℝ] E →L[ℝ] ℝ) (L : ℂ →L[ℝ] E) (a : ℂ) :
    B (L a) (L a) + B (L (a * Complex.I)) (L (a * Complex.I)) =
      ‖a‖ ^ 2 * (B (L 1) (L 1) + B (L Complex.I) (L Complex.I)) := by
  have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im a).symm
  have haI : a * Complex.I = -a.im • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hnorm : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hL := congrArg L ha
  have hLI := congrArg L haI
  simp only [map_add, map_smul] at hL hLI
  rw [hL, hLI, hnorm]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem diskMapEnergyDensity_comp_hasDerivAt_aux
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {φ : ℂ → ℂ} {a z : ℂ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (φ z)) (hφ : HasDerivAt φ a z) :
    diskMapEnergyDensity g (U ∘ φ) z = ‖a‖ ^ 2 * diskMapEnergyDensity g U (φ z) := by
  unfold diskMapEnergyDensity
  simp only [Function.comp_apply, diskMapPartial_comp_hasDerivAt_aux hU hφ, mul_one]
  have h := quadratic_sum_complex_mul_aux (g.inner (U (φ z)) : E →L[ℝ] E →L[ℝ] ℝ)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (φ z) : ℂ →L[ℝ] E) a
  simpa only [diskMapPartial, mul_div_assoc] using! congrArg (fun t : ℝ => t / 2) h

private theorem diskMapEnergyDensity_comp_differentiableAt_aux
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {φ : ℂ → ℂ} {z : ℂ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    diskMapEnergyDensity g (U ∘ φ) z =
      ‖deriv φ z‖ ^ 2 * diskMapEnergyDensity g U (φ z) :=
  diskMapEnergyDensity_comp_hasDerivAt_aux g hU hφ.hasDerivAt

private theorem abs_det_complex_smul_one_aux (a : ℂ) :
    |(a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.det| = ‖a‖ ^ 2 := by
  have heq : (a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap =
      ((a • (1 : ℂ →L[ℂ] ℂ)).toLinearMap).restrictScalars ℝ := by
    ext z
    rfl
  rw [heq, LinearMap.det_restrictScalars]
  have hd : ((a • (1 : ℂ →L[ℂ] ℂ)).toLinearMap).det = a := by
    change (a • (1 : ℂ →ₗ[ℂ] ℂ)).det = a
    simp
  rw [hd, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

theorem integral_dirichletEnergy_comp_eq_of_det
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {φ ψ : ℂ → ℂ} {s : Set ℂ}
    {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hs : MeasurableSet s) (hi : ∀ z ∈ s, ψ (φ z) = z)
    (hconf : ∀ᵐ z ∂(volume.restrict s),
      diskMapEnergyDensity g (U ∘ φ) z =
        |(fderiv ℝ φ z).toLinearMap.det| * diskMapEnergyDensity g U (φ z)) :
    ∫ z in s, diskMapEnergyDensity g (U ∘ φ) z =
      ∫ w in φ '' s, diskMapEnergyDensity g U w := by
  have hinj : InjOn φ s := fun x hx y hy he => by
    simpa only [hi x hx, hi y hy] using congrArg ψ he
  rw [DifferentialGeometry.Analysis.integral_image_eq_integral_abs_det_of_lipschitz hφ hs hinj]
  apply integral_congr_ae
  filter_upwards [hconf] with z hz
  rw [hz, smul_eq_mul]

theorem integral_dirichletEnergy_comp_eq_of_conformal
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {φ ψ : ℂ → ℂ} {s : Set ℂ}
    {K L : ℝ≥0} (hφ : LipschitzWith K φ) (hψ : LipschitzWith L ψ)
    (hs : MeasurableSet s) (hi : ∀ z ∈ s, ψ (φ z) = z)
    (hhol : ∀ᵐ z ∂(volume.restrict s), DifferentiableAt ℂ φ z)
    (hU : ∀ᵐ w ∂volume, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U w) :
    ∫ z in s, diskMapEnergyDensity g (U ∘ φ) z =
      ∫ w in φ '' s, diskMapEnergyDensity g U w := by
  apply integral_dirichletEnergy_comp_eq_of_det g hφ hs hi
  have hUa := DifferentialGeometry.Analysis.ae_comp_of_lipschitz_leftInverse_on hψ hi hU
  filter_upwards [hhol, ae_restrict_of_ae hUa, ae_restrict_mem hs] with z hz hUz hzs
  rw [diskMapEnergyDensity_comp_differentiableAt_aux g (hUz hzs) hz,
    hz.hasDerivAt.complexToReal_fderiv.fderiv, abs_det_complex_smul_one_aux]

end DifferentialGeometry.Geometry
