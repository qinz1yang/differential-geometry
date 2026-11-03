module

public import DifferentialGeometry.Geometry.Measure.Area.ManifoldRademacher
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Lipschitz

@[expose] public section

section

set_option autoImplicit false
noncomputable section

open Manifold Set MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_sq_le_two_mul_norm_one_sq_add_norm_I_sq (A : ℂ →L[ℝ] F) :
    ‖A‖ ^ 2 ≤ 2 * (‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2) := by
  have hA : ‖A‖ ≤ ‖A 1‖ + ‖A Complex.I‖ := by
    refine A.opNorm_le_bound (by positivity) fun z => ?_
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
    have hAz := congrArg A hz
    simp only [map_add, map_smul] at hAz
    calc
      ‖A z‖ ≤ |z.re| * ‖A 1‖ + |z.im| * ‖A Complex.I‖ := by
        rw [hAz]
        simpa only [norm_smul, Real.norm_eq_abs] using
          norm_add_le (z.re • A 1) (z.im • A Complex.I)
      _ ≤ ‖z‖ * ‖A 1‖ + ‖z‖ * ‖A Complex.I‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg _))
      _ = (‖A 1‖ + ‖A Complex.I‖) * ‖z‖ := by ring
  have hsq := mul_self_le_mul_self (norm_nonneg A) hA
  nlinarith [sq_nonneg (‖A 1‖ - ‖A Complex.I‖)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

omit [FiniteDimensional ℝ E] [T3Space M] in
theorem norm_fderiv_comp_sq_le_diskMapEnergyDensity_of_metric_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} {C : ℝ≥0}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    (hC : ∀ p (v : TangentSpace 𝓘(ℝ, E) p),
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ p v : F)‖ ≤ C * Real.sqrt (g.inner p v v))
    {u : ℂ → M} {z : ℂ} (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z) :
    ‖fderiv ℝ (Φ ∘ u) z‖ ^ 2 ≤ 4 * (C : ℝ) ^ 2 * diskMapEnergyDensity g u z := by
  have hchain : fderiv ℝ (Φ ∘ u) z =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ (u z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z) := by
    have h := mfderiv_comp z (hΦ.mdifferentiableAt one_ne_zero) hu
    rw [mfderiv_eq_fderiv] at h
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (u z))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using! hv
  have hdir (v : ℂ) : ‖fderiv ℝ (Φ ∘ u) z v‖ ^ 2 ≤
      (C : ℝ) ^ 2 * g.inner (u z) (diskMapPartial u z v) (diskMapPartial u z v) := by
    rw [hchain]
    change ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ (u z)) (diskMapPartial u z v)‖ ^ 2 ≤ _
    have h := hC (u z) (diskMapPartial u z v)
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg C.coe_nonneg (Real.sqrt_nonneg _))).mpr h
    simpa only [mul_pow, Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g (u z) _)] using hs
  have hnorm := norm_sq_le_two_mul_norm_one_sq_add_norm_I_sq (fderiv ℝ (Φ ∘ u) z)
  have h₁ := hdir 1
  have hI := hdir Complex.I
  unfold diskMapEnergyDensity
  nlinarith

variable [CompleteSpace F]

theorem integral_norm_fderiv_comp_sq_le_of_metric_mfderiv_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} {C : ℝ≥0}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    (hC : ∀ p (v : TangentSpace 𝓘(ℝ, E) p),
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ p v : F)‖ ≤ C * Real.sqrt (g.inner p v v))
    {u : ℂ → M} {K : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (K : ℝ≥0∞) * edist x y)
    {S : Set ℂ} (hS : volume S ≠ ⊤) :
    ∫ z in S, ‖fderiv ℝ (Φ ∘ u) z‖ ^ 2 ≤
      4 * (C : ℝ) ^ 2 * ∫ z in S, diskMapEnergyDensity g u z := by
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  have hdensity : IntegrableOn (diskMapEnergyDensity g u) S :=
    integrableOn_diskMapEnergyDensity_of_lipschitz g hu S
  have hpoint : ∀ᵐ z ∂volume.restrict S,
      ‖fderiv ℝ (Φ ∘ u) z‖ ^ 2 ≤ 4 * (C : ℝ) ^ 2 * diskMapEnergyDensity g u z := by
    filter_upwards [ae_restrict_of_ae (s := S)
      (ae_mdifferentiableAt_of_riemannian_lipschitz g hu)] with z hz
    exact norm_fderiv_comp_sq_le_diskMapEnergyDensity_of_metric_bound g hΦ hC hz
  have hInt : IntegrableOn (fun z => ‖fderiv ℝ (Φ ∘ u) z‖ ^ 2) S := by
    apply (hdensity.const_mul (4 * (C : ℝ) ^ 2)).mono'
      ((measurable_fderiv ℝ (Φ ∘ u)).norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hpoint] with z hz
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hz
  simpa only [integral_const_mul] using
    integral_mono_ae hInt (hdensity.const_mul (4 * (C : ℝ) ^ 2)) hpoint

end DifferentialGeometry.Geometry

end

end
