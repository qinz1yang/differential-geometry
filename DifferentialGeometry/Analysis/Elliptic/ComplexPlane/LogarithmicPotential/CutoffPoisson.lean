module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.Distribution
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.WeakLaplacianRegularity
public import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity
public import DifferentialGeometry.Geometry.Curvature.IndexFormPointwiseGE

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff Convolution NNReal RealInnerProductSpace

section TruncatedGradientSource

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff Interval RealInnerProductSpace

namespace DifferentialGeometry.Analysis

def logGradient (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (‖z‖ ^ 2)⁻¹ • innerSL ℝ z

private theorem norm_logGradient (z : ℂ) : ‖logGradient z‖ = ‖z‖⁻¹ := by
  rw [logGradient, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), innerSL_apply_norm]
  by_cases hz : z = 0
  · simp [hz]
  · field_simp [norm_ne_zero_iff.mpr hz]

private theorem locallyIntegrable_logGradient :
    LocallyIntegrable logGradient (volume : Measure ℂ) := by
  apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Complex.finrank_real_complex])
    (by norm_num [Complex.finrank_real_complex])
  · exact Eventually.of_forall fun z => by
      simp only [norm_logGradient, Real.rpow_neg_one, one_mul, le_refl]
  · exact (((continuous_norm.pow 2).measurable.inv).stronglyMeasurable.smul
      (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).continuous.stronglyMeasurable).aestronglyMeasurable

private theorem locallyIntegrable_logGradient_apply (v : ℂ) :
    LocallyIntegrable (fun z => logGradient z v) (volume : Measure ℂ) := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
    (locallyIntegrable_logGradient.integrableOn_isCompact hK)

private theorem continuous_angular_integral {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) :
    Continuous (fun r : ℝ => ∫ θ in -Real.pi..Real.pi, f (r, θ)) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure ℝ)) (f := fun r θ => f (r, θ)) (by convert! hf)
    (isCompact_Icc : IsCompact (Icc (-Real.pi) Real.pi))
  have he (r : ℝ) : (∫ θ in -Real.pi..Real.pi, f (r, θ)) =
      ∫ θ in Icc (-Real.pi) Real.pi, f (r, θ) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))
  simp_rw [he]
  exact h

theorem tendsto_abs_mul_abs_log_zero :
    Tendsto (fun r : ℝ => |r| * |Real.log r|) (𝓝 0) (𝓝 0) := by
  simpa only [abs_mul, abs_zero] using tendsto_self_mul_log_nhds_zero.abs

private theorem tendsto_log_flux_zero {ψ : ℂ → ℝ} (hψ : Continuous ψ) (v : ℂ) :
    Tendsto (fun r : ℝ => ∫ θ in -Real.pi..Real.pi,
      (r * Real.log r) * ψ (Complex.polarCoord.symm (r, θ)) *
        (v.re * Real.cos θ + v.im * Real.sin θ)) (𝓝 0) (𝓝 0) := by
  let A (r : ℝ) := ∫ θ in -Real.pi..Real.pi,
    ψ (Complex.polarCoord.symm (r, θ)) *
      (v.re * Real.cos θ + v.im * Real.sin θ)
  have hA : Continuous A := by
    have hp : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact continuous_angular_integral
      (f := fun p : ℝ × ℝ => ψ (Complex.polarCoord.symm p) *
        (v.re * Real.cos p.2 + v.im * Real.sin p.2))
      ((hψ.comp hp).mul (by fun_prop))
  have h := tendsto_self_mul_log_nhds_zero.mul (hA.tendsto 0)
  simp only [zero_mul] at h
  apply h.congr'
  exact Eventually.of_forall fun r => by
    dsimp only [A]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext θ
    ring

private theorem divergence_log_test {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (v : ℂ) {z : ℂ} (hz : z ≠ 0) :
    complexDivergence
      (fun q => (ψ q * Real.log ‖q‖) * v.re)
      (fun q => (ψ q * Real.log ‖q‖) * v.im) z =
      Real.log ‖z‖ * fderiv ℝ ψ z v + ψ z * logGradient z v := by
  have hdψ := hψ.differentiable (by norm_num) z
  have hdlog := (hasFDerivAt_log_norm_complex hz).differentiableAt
  have hdprod : DifferentiableAt ℝ (fun q : ℂ => ψ q * Real.log ‖q‖) z :=
    hdψ.mul hdlog
  unfold complexDivergence
  rw [fderiv_mul_const hdprod, fderiv_mul_const hdprod,
    fderiv_fun_mul hdψ hdlog, (hasFDerivAt_log_norm_complex hz).fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
  rw [Geometry.clm1_expand (fderiv ℝ ψ z) v, Geometry.clm1_expand (logGradient z) v]
  dsimp only [logGradient]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

private theorem integral_log_directional_test {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ) (v : ℂ) :
    (∫ z : ℂ, Real.log ‖z‖ * fderiv ℝ ψ z v) =
      -(∫ z : ℂ, ψ z * logGradient z v) := by
  have hi₁ : Integrable (fun z : ℂ => Real.log ‖z‖ * fderiv ℝ ψ z v) :=
    locallyIntegrable_log_norm_complex.integrable_smul_right_of_hasCompactSupport
      ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (hcψ.fderiv_apply ℝ v)
  have hi₂ : Integrable (fun z : ℂ => ψ z * logGradient z v) :=
    (locallyIntegrable_logGradient_apply v).integrable_smul_left_of_hasCompactSupport
      hψ.continuous hcψ
  let f (z : ℂ) := Real.log ‖z‖ * fderiv ℝ ψ z v + ψ z * logGradient z v
  have hi : Integrable f := hi₁.add hi₂
  obtain ⟨R, hR, hs⟩ := hcψ.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hout (z : ℂ) (hz : R ≤ ‖z‖) : z ∉ tsupport ψ := by
    intro hm
    have hlt : ‖z‖ < R := by simpa only [mem_ball_zero_iff] using hs hm
    exact (not_lt_of_ge hz) hlt
  have heq : (∫ z in {z : ℂ | ‖z‖ ≤ R}, f z) = ∫ z : ℂ, f z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hn := hout z (le_of_not_ge hz)
    simp only [f, fderiv_of_notMem_tsupport ℝ hn,
      image_eq_zero_of_notMem_tsupport hn, _root_.zero_apply, mul_zero, zero_mul, add_zero]
  have hlim := (tendsto_integral_annulus_zero (R := R) hi.integrableOn).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  rw [heq] at hlim
  have hann {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
      (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, f z) =
        -(∫ θ in -Real.pi..Real.pi,
          (r * Real.log r) * ψ (Complex.polarCoord.symm (r, θ)) *
            (v.re * Real.cos θ + v.im * Real.sin θ)) := by
    have hlog (z : ℂ) (hz : ‖z‖ ∈ Icc r R) :
        ContDiffAt ℝ 1 (fun q : ℂ => Real.log ‖q‖) z := by
      have hn : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hr.trans_le hz.1))
      exact ((contDiffAt_id.norm ℝ hn).log (norm_ne_zero_iff.mpr hn))
    have hd := integral_complexDivergence_annulus
      (F := fun q => (ψ q * Real.log ‖q‖) * v.re)
      (G := fun q => (ψ q * Real.log ‖q‖) * v.im) hr hrR
      (fun z hz => ((hψ.contDiffAt.mul (hlog z hz)).mul contDiffAt_const))
      (fun z hz => ((hψ.contDiffAt.mul (hlog z hz)).mul contDiffAt_const))
    have hleft : (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, f z) =
        ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, complexDivergence
          (fun q => (ψ q * Real.log ‖q‖) * v.re)
          (fun q => (ψ q * Real.log ‖q‖) * v.im) z := by
      apply setIntegral_congr_fun (measurableSet_Icc.preimage measurable_norm)
      intro z hz
      exact (divergence_log_test hψ v
        (norm_ne_zero_iff.mp (ne_of_gt (hr.trans_le hz.1)))).symm
    rw [hleft, hd]
    have hedge (θ : ℝ) : ψ (Complex.polarCoord.symm (R, θ)) = 0 :=
      image_eq_zero_of_notMem_tsupport (hout _
        (by rw [Complex.norm_polarCoord_symm, abs_of_pos hR]))
    simp only [hedge, zero_mul, zero_add, mul_zero, intervalIntegral.integral_zero, zero_sub]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    ring
  have hflux := ((tendsto_log_flux_zero hψ.continuous v).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)).neg
  simp only [neg_zero] at hflux
  have hzero : Tendsto (fun r : ℝ => ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, f z)
      (𝓝[>] 0) (𝓝 0) := by
    apply hflux.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hR).filter_mono inf_le_left] with r hr hrR
    exact (hann hr hrR.le).symm
  have h := tendsto_nhds_unique hlim hzero
  rw [show (∫ z : ℂ, f z) = (∫ z : ℂ, Real.log ‖z‖ * fderiv ℝ ψ z v) +
    (∫ z : ℂ, ψ z * logGradient z v) from integral_add hi₁ hi₂] at h
  linarith

def truncatedLogKernel (χ : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(2 * Real.pi)⁻¹ * (χ z * Real.log ‖z‖)

def truncatedLogGradient (χ : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-(2 * Real.pi)⁻¹) •
    (Real.log ‖z‖ • fderiv ℝ χ z + χ z • logGradient z)

theorem hasFDerivAt_truncatedLogKernel {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (truncatedLogKernel χ) (truncatedLogGradient χ z) z := by
  have h := (((hχ.differentiable (by norm_num) z).hasFDerivAt).mul
    (hasFDerivAt_log_norm_complex hz)).const_mul (-(2 * Real.pi)⁻¹)
  change HasFDerivAt (fun y : ℂ => -(2 * Real.pi)⁻¹ * (χ y * Real.log ‖y‖)) _ z
  simpa only [Pi.mul_apply, truncatedLogGradient, logGradient, add_comm] using h

theorem norm_truncatedLogGradient_le (χ : ℂ → ℝ) (z : ℂ) :
    ‖truncatedLogGradient χ z‖ ≤ (2 * Real.pi)⁻¹ *
      (|Real.log ‖z‖| * ‖fderiv ℝ χ z‖ + |χ z| * ‖z‖⁻¹) := by
  rw [truncatedLogGradient, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_logGradient])

theorem integrable_truncatedLogKernel {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ) :
    Integrable (truncatedLogKernel χ) (volume : Measure ℂ) := by
  exact (locallyIntegrable_log_norm_complex.integrable_smul_left_of_hasCompactSupport
    hχ.continuous hcχ).const_mul _

theorem integrable_truncatedLogGradient {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ) :
    Integrable (truncatedLogGradient χ) (volume : Measure ℂ) := by
  have h₁ := locallyIntegrable_log_norm_complex.integrable_smul_right_of_hasCompactSupport
    (hχ.continuous_fderiv (by norm_num)) (hcχ.fderiv ℝ)
  have h₂ := locallyIntegrable_logGradient.integrable_smul_left_of_hasCompactSupport
    hχ.continuous hcχ
  exact (h₁.add h₂).smul (-(2 * Real.pi)⁻¹ : ℝ)

theorem truncatedLogGradient_eq_near_zero {χ : ℂ → ℝ}
    (hχ : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ)) :
    truncatedLogGradient χ =ᶠ[𝓝 (0 : ℂ)]
      fun z => (-(2 * Real.pi)⁻¹) • ((‖z‖ ^ 2)⁻¹ • innerSL ℝ z) := by
  filter_upwards [hχ, hχ.fderiv (𝕜 := ℝ)] with z hz hdz
  rw [fderiv_const_apply] at hdz
  simp only [truncatedLogGradient, logGradient, hz, hdz,
    smul_zero, zero_add, one_smul]

theorem norm_truncatedLogGradient_eq_near_zero {χ : ℂ → ℝ}
    (hχ : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ)) :
    (fun z => ‖truncatedLogGradient χ z‖) =ᶠ[𝓝 (0 : ℂ)]
      fun z => (2 * Real.pi)⁻¹ * ‖z‖⁻¹ := by
  filter_upwards [truncatedLogGradient_eq_near_zero hχ] with z hz
  rw [hz]
  change ‖(-(2 * Real.pi)⁻¹) • logGradient z‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), norm_logGradient]

theorem integrable_and_integral_truncatedLogKernel_directional_test
    {χ φ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (v : ℂ) :
    Integrable (fun z : ℂ => truncatedLogKernel χ z * fderiv ℝ φ z v) ∧
    Integrable (fun z : ℂ => φ z * truncatedLogGradient χ z v) ∧
    (∫ z : ℂ, truncatedLogKernel χ z * fderiv ℝ φ z v) =
      -(∫ z : ℂ, φ z * truncatedLogGradient χ z v) := by
  let a (z : ℂ) := Real.log ‖z‖ * (χ z * fderiv ℝ φ z v)
  let b (z : ℂ) := Real.log ‖z‖ * (φ z * fderiv ℝ χ z v)
  let c (z : ℂ) := (χ z * φ z) * logGradient z v
  have ha : Integrable a :=
    locallyIntegrable_log_norm_complex.integrable_smul_right_of_hasCompactSupport
      (hχ.continuous.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const))
      hcχ.mul_right
  have hb : Integrable b :=
    locallyIntegrable_log_norm_complex.integrable_smul_right_of_hasCompactSupport
      (hφ.continuous.mul ((hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const))
      hcφ.mul_right
  have hc : Integrable c :=
    (locallyIntegrable_logGradient_apply v).integrable_smul_left_of_hasCompactSupport
      (hχ.continuous.mul hφ.continuous) hcχ.mul_right
  have hweak := integral_log_directional_test (hχ.mul hφ) hcχ.mul_right v
  have hexp : (fun z : ℂ => Real.log ‖z‖ * fderiv ℝ (fun q => χ q * φ q) z v) =
      fun z => a z + b z := by
    funext z
    rw [fderiv_fun_mul (hχ.differentiable (by norm_num) z)
      (hφ.differentiable (by norm_num) z)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, a, b]
    ring
  rw [hexp, integral_add ha hb] at hweak
  have he₁ : (fun z : ℂ => truncatedLogKernel χ z * fderiv ℝ φ z v) =
      fun z => -(2 * Real.pi)⁻¹ * a z := by
    funext z
    dsimp [truncatedLogKernel, a]
    ring
  have he₂ : (fun z : ℂ => φ z * truncatedLogGradient χ z v) =
      fun z => -(2 * Real.pi)⁻¹ * (b z + c z) := by
    funext z
    simp only [truncatedLogGradient, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, b, c]
    ring
  rw [he₁, he₂]
  refine ⟨ha.const_mul _, (hb.add hc).const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_add hb hc]
  change (∫ z, a z) + (∫ z, b z) = -(∫ z, c z) at hweak
  linear_combination (-(2 * Real.pi)⁻¹) * hweak

end DifferentialGeometry.Analysis

end
end TruncatedGradientSource

section CutoffPoissonSource

namespace DifferentialGeometry.Analysis

def cutoffLogError (χ : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(2 * Real.pi)⁻¹ * (Real.log ‖z‖ * Laplacian.laplacian χ z +
    2 * (‖z‖ ^ 2)⁻¹ * fderiv ℝ χ z z)

private theorem contDiff_laplacian {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (Laplacian.laplacian χ) := by
  have hdd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ)) :=
    (hχ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have he : Laplacian.laplacian χ = fun z => fderiv ℝ (fderiv ℝ χ) z 1 1 +
      fderiv ℝ (fderiv ℝ χ) z Complex.I Complex.I :=
    funext (DifferentialGeometry.Analysis.laplacian_complex_eq_fderiv χ)
  rw [he]
  exact ((hdd.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((hdd.clm_apply contDiff_const).clm_apply contDiff_const)

private theorem partial_contDiff {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (v : ℂ) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ χ z v) :=
  (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem derivatives_zero_near_zero {χ : ℂ → ℝ}
    (hχ : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ χ z = 0 ∧ Laplacian.laplacian χ z = 0 := by
  have hD : fderiv ℝ χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ →L[ℝ] ℝ) := by
    filter_upwards [hχ.fderiv (𝕜 := ℝ)] with z hz
    simpa only [fderiv_const_apply] using hz
  have hDD := hD.fderiv (𝕜 := ℝ)
  filter_upwards [hD, hDD] with z hz hzz
  rw [fderiv_const_apply] at hzz
  refine ⟨hz, ?_⟩
  simp only [DifferentialGeometry.Analysis.laplacian_complex_eq_fderiv, hzz, _root_.zero_apply, add_zero]

theorem cutoffLogError_eq_zero_near_zero {χ : ℂ → ℝ}
    (hχ : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ)) :
    cutoffLogError χ =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
  filter_upwards [derivatives_zero_near_zero hχ] with z hz
  simp only [cutoffLogError, hz.1, hz.2, _root_.zero_apply, mul_zero, add_zero]

theorem contDiff_cutoffLogError {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχone : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ)) :
    ContDiff ℝ ∞ (cutoffLogError χ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq (cutoffLogError_eq_zero_near_zero hχone)
  · have hn : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖) z := contDiffAt_id.norm ℝ hz
    have hlog := hn.log (norm_ne_zero_iff.mpr hz)
    have hinv := (hn.pow 2).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    exact contDiffAt_const.mul
      ((hlog.mul (contDiff_laplacian hχ).contDiffAt).add
        ((contDiffAt_const.mul hinv).mul
          ((hχ.fderiv_right (m := ∞) (by simp)).contDiffAt.clm_apply contDiffAt_id)))

theorem hasCompactSupport_cutoffLogError {χ : ℂ → ℝ}
    (hcχ : HasCompactSupport χ) : HasCompactSupport (cutoffLogError χ) := by
  apply hcχ.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport χ)
  intro z hz
  contrapose! hz
  have hL : Laplacian.laplacian χ z = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hz (tsupport_laplacian_subset χ h))
  simp [Function.mem_support, cutoffLogError, hL, fderiv_of_notMem_tsupport ℝ hz]

private theorem hasCompactSupport_truncatedLogKernel {χ : ℂ → ℝ}
    (hcχ : HasCompactSupport χ) : HasCompactSupport (truncatedLogKernel χ) := by
  have h : HasCompactSupport (fun z : ℂ => χ z * Real.log ‖z‖) := hcχ.mul_right
  exact h.mul_left

private theorem fderiv_partial {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (z v w : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ χ y v) z w = fderiv ℝ (fderiv ℝ χ) z w v := by
  rw [fderiv_clm_apply ((hχ.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) z) (differentiableAt_const v)]
  simp

private theorem laplacian_product {χ φ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hφ : ContDiff ℝ 2 φ) (z : ℂ) :
    Laplacian.laplacian (fun y => χ y * φ y) z =
      χ z * Laplacian.laplacian φ z + Laplacian.laplacian χ z * φ z +
        2 * (fderiv ℝ χ z 1 * fderiv ℝ φ z 1 +
          fderiv ℝ χ z Complex.I * fderiv ℝ φ z Complex.I) := by
  have he := congrArg (fderiv ℝ φ z)
    (Complex.orthonormalBasisOneI.sum_repr' (gradient χ z))
  simp only [inner_gradient_right, conj_trivial, Fin.sum_univ_two,
    Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  simp only [map_add, map_smul, smul_eq_mul] at he
  have h := (hχ.contDiffAt (x := z)).laplacian_fun_smul (hφ.contDiffAt (x := z))
  simp only [smul_eq_mul] at h
  rw [← he] at h
  exact h.trans (by ring)

private theorem cutoffLogError_as_partials {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (z : ℂ) :
    cutoffLogError χ z =
      2 * (truncatedLogGradient (fun y => fderiv ℝ χ y 1) z 1 +
        truncatedLogGradient (fun y => fderiv ℝ χ y Complex.I) z Complex.I) -
      truncatedLogKernel (Laplacian.laplacian χ) z := by
  change -(2 * Real.pi)⁻¹ * (Real.log ‖z‖ * Laplacian.laplacian χ z +
      2 * (‖z‖ ^ 2)⁻¹ * fderiv ℝ χ z z) =
    2 * (-(2 * Real.pi)⁻¹ *
      (Real.log ‖z‖ * fderiv ℝ (fun y => fderiv ℝ χ y 1) z 1 +
        fderiv ℝ χ z 1 * ((‖z‖ ^ 2)⁻¹ * ⟪z, (1 : ℂ)⟫_ℝ)) +
      -(2 * Real.pi)⁻¹ *
      (Real.log ‖z‖ * fderiv ℝ (fun y => fderiv ℝ χ y Complex.I) z Complex.I +
        fderiv ℝ χ z Complex.I * ((‖z‖ ^ 2)⁻¹ * ⟪z, Complex.I⟫_ℝ))) -
      -(2 * Real.pi)⁻¹ * (Laplacian.laplacian χ z * Real.log ‖z‖)
  rw [fderiv_partial hχ, fderiv_partial hχ, DifferentialGeometry.Analysis.laplacian_complex_eq_fderiv,
    Geometry.clm1_expand (fderiv ℝ χ z) z]
  simp [real_inner_eq_re_inner]
  ring

theorem integrable_and_integral_truncatedLogKernel_laplacian_test
    {χ φ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hχone : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ))
    (hφ : ContDiff ℝ 2 φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun z : ℂ => truncatedLogKernel χ z * Laplacian.laplacian φ z) ∧
    Integrable (fun z : ℂ => φ z * cutoffLogError χ z) ∧
    (∫ z : ℂ, truncatedLogKernel χ z * Laplacian.laplacian φ z) =
      -φ 0 + ∫ z : ℂ, φ z * cutoffLogError χ z := by
  let d₁ (z : ℂ) := fderiv ℝ χ z 1
  let d₂ (z : ℂ) := fderiv ℝ χ z Complex.I
  let a (z : ℂ) := truncatedLogKernel χ z * Laplacian.laplacian φ z
  let b (z : ℂ) := truncatedLogKernel (Laplacian.laplacian χ) z * φ z
  let p₁ (z : ℂ) := truncatedLogKernel d₁ z * fderiv ℝ φ z 1
  let p₂ (z : ℂ) := truncatedLogKernel d₂ z * fderiv ℝ φ z Complex.I
  let q₁ (z : ℂ) := φ z * truncatedLogGradient d₁ z 1
  let q₂ (z : ℂ) := φ z * truncatedLogGradient d₂ z Complex.I
  have hd₁ := partial_contDiff hχ (1 : ℂ)
  have hd₂ := partial_contDiff hχ Complex.I
  have hi₁ := integrable_and_integral_truncatedLogKernel_directional_test
    (hd₁.of_le (by simp)) (hcχ.fderiv_apply ℝ 1) (hφ.of_le (by norm_num)) hcφ 1
  have hi₂ := integrable_and_integral_truncatedLogKernel_directional_test
    (hd₂.of_le (by simp)) (hcχ.fderiv_apply ℝ Complex.I)
    (hφ.of_le (by norm_num)) hcφ Complex.I
  change Integrable p₁ ∧ Integrable q₁ ∧ (∫ z, p₁ z) = -(∫ z, q₁ z) at hi₁
  change Integrable p₂ ∧ Integrable q₂ ∧ (∫ z, p₂ z) = -(∫ z, q₂ z) at hi₂
  have ha : Integrable a := by
    have hi := locallyIntegrable_log_norm_complex.integrable_smul_right_of_hasCompactSupport
      (hχ.continuous.mul (continuous_laplacian_complex hφ)) hcχ.mul_right
    convert hi.const_mul (-(2 * Real.pi)⁻¹) using 1
    ext z
    dsimp [a, truncatedLogKernel]
    ring
  have hb : Integrable b := by
    have hcL : HasCompactSupport (Laplacian.laplacian χ) :=
      hcχ.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset χ)
    have hi := locallyIntegrable_log_norm_complex.integrable_smul_right_of_hasCompactSupport
      ((contDiff_laplacian hχ).continuous.mul hφ.continuous)
      hcL.mul_right
    convert hi.const_mul (-(2 * Real.pi)⁻¹) using 1
    ext z
    dsimp [b, truncatedLogKernel]
    ring
  have hexp : (fun z : ℂ => -(2 * Real.pi)⁻¹ *
      (Real.log ‖z‖ * Laplacian.laplacian (fun y => χ y * φ y) z)) =
      fun z => a z + b z + 2 * (p₁ z + p₂ z) := by
    funext z
    rw [laplacian_product (hχ.of_le (by simp)) hφ]
    dsimp only [a, b, p₁, p₂, d₁, d₂, truncatedLogKernel]
    ring
  have herr : (fun z : ℂ => φ z * cutoffLogError χ z) =
      fun z => 2 * (q₁ z + q₂ z) - b z := by
    funext z
    rw [cutoffLogError_as_partials hχ]
    dsimp only [q₁, q₂, d₁, d₂, b]
    ring
  have hierr : Integrable (fun z : ℂ => φ z * cutoffLogError χ z) := by
    rw [herr]
    exact ((hi₁.2.1.add hi₂.2.1).const_mul 2).sub hb
  have hfund := integral_log_norm_mul_laplacian (f := fun y => χ y * φ y) hcχ.mul_right
    ((hχ.of_le (by simp) : ContDiff ℝ 2 χ).mul hφ)
  change (∫ z : ℂ, Real.log ‖z‖ * Laplacian.laplacian (fun y => χ y * φ y) z) =
    (2 * Real.pi) * (χ 0 * φ 0) at hfund
  have hχ0 : χ 0 = 1 := hχone.self_of_nhds
  have hfund' : (∫ z : ℂ, -(2 * Real.pi)⁻¹ *
      (Real.log ‖z‖ * Laplacian.laplacian (fun y => χ y * φ y) z)) = -φ 0 := by
    rw [integral_const_mul, hfund, hχ0, one_mul]
    field_simp [Real.pi_ne_zero]
  rw [hexp, integral_add (f := fun z : ℂ => a z + b z)
    (g := fun z => 2 * (p₁ z + p₂ z)) (ha.add hb) ((hi₁.1.add hi₂.1).const_mul 2),
    integral_add ha hb, integral_const_mul, integral_add hi₁.1 hi₂.1,
    hi₁.2.2, hi₂.2.2] at hfund'
  refine ⟨ha, hierr, ?_⟩
  rw [herr, integral_sub (f := fun z : ℂ => 2 * (q₁ z + q₂ z))
    ((hi₁.2.1.add hi₂.2.1).const_mul 2) hb,
    integral_const_mul, integral_add hi₁.2.1 hi₂.2.1]
  change (∫ z, a z) = _
  linarith

section Banach

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def cutoffLogPotential (χ : ℂ → ℝ) (f : ℂ → F) : ℂ → F :=
  truncatedLogKernel χ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

variable [CompleteSpace F]

private theorem integrable_and_integral_test_convolution
    {k : ℂ → ℝ} (hk : Integrable k) {f : ℂ → F} (hf : Integrable f)
    {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun z : ℂ => ψ z • (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z) ∧
    Integrable (fun w : ℂ => (∫ y : ℂ, k y * ψ (y + w)) • f w) ∧
    (∫ z : ℂ, ψ z • (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z) =
      ∫ w : ℂ, (∫ y : ℂ, k y * ψ (y + w)) • f w := by
  let J (z w : ℂ) : F := ψ z • (k (z - w) • f w)
  obtain ⟨C, hC⟩ := hcψ.exists_bound_of_continuous hψ
  have hj : Integrable (Function.uncurry J) (volume.prod volume) := by
    have hb := (hf.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ).flip hk).bdd_smul
      C (hψ.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p : ℂ × ℂ => hC p.1)
    change Integrable (fun p : ℂ × ℂ => ψ p.1 • (k (p.1 - p.2) • f p.2))
      (volume.prod volume) at hb
    exact hb
  have hleft (z : ℂ) : (∫ w : ℂ, J z w) =
      ψ z • (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z := by
    rw [convolution_eq_swap]
    change (∫ w : ℂ, ψ z • (k (z - w) • f w)) = _
    rw [integral_smul]
    rfl
  have hright (w : ℂ) : (∫ z : ℂ, J z w) =
      (∫ y : ℂ, k y * ψ (y + w)) • f w := by
    calc
      _ = (∫ z : ℂ, ψ z * k (z - w)) • f w := by
        simp only [J, smul_smul, integral_smul_const]
      _ = _ := by
        rw [← integral_add_right_eq_self (fun z : ℂ => ψ z * k (z - w)) w]
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by simp only [add_sub_cancel_right, mul_comm]
  refine ⟨hj.integral_prod_left.congr (Eventually.of_forall hleft),
    hj.integral_prod_right.congr (Eventually.of_forall hright), ?_⟩
  calc
    _ = ∫ z : ℂ, ∫ w : ℂ, J z w :=
      integral_congr_ae (Eventually.of_forall fun z => (hleft z).symm)
    _ = ∫ w : ℂ, ∫ z : ℂ, J z w := integral_integral_swap hj
    _ = _ := integral_congr_ae (Eventually.of_forall hright)

private theorem laplacian_translate (φ : ℂ → ℝ) (w y : ℂ) :
    Laplacian.laplacian (fun z => φ (z + w)) y = Laplacian.laplacian φ (y + w) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]

theorem weak_laplacian_cutoffLogPotential
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hχone : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ))
    {f : ℂ → F} (hf : Continuous f) (hcf : HasCompactSupport f)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ 2 φ) (hcφ : HasCompactSupport φ) :
    (∫ z : ℂ, Laplacian.laplacian φ z • cutoffLogPotential χ f z) =
      ∫ z : ℂ, φ z • (-f z +
        (cutoffLogError χ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z) := by
  have hk := integrable_truncatedLogKernel (hχ.of_le (by simp)) hcχ
  have hH := contDiff_cutoffLogError hχ hχone
  have hcH := hasCompactSupport_cutoffLogError hcχ
  have hiH : Integrable (cutoffLogError χ) := hH.continuous.integrable_of_hasCompactSupport hcH
  have hif : Integrable f := hf.integrable_of_hasCompactSupport hcf
  have hp := integrable_and_integral_test_convolution hk hif
    (continuous_laplacian_complex hφ)
    (hcφ.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset φ))
  have he := integrable_and_integral_test_convolution hiH hif hφ.continuous hcφ
  obtain ⟨C, hC⟩ := hcφ.exists_bound_of_continuous hφ.continuous
  have hifφ : Integrable (fun z : ℂ => φ z • f z) :=
    hif.bdd_smul C hφ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hneg : Integrable (fun z : ℂ => -(φ z • f z)) := hifφ.neg
  have hshift (w : ℂ) :
      (∫ y : ℂ, truncatedLogKernel χ y * Laplacian.laplacian φ (y + w)) =
        -φ w + ∫ y : ℂ, cutoffLogError χ y * φ (y + w) := by
    have hφw : ContDiff ℝ 2 (fun y : ℂ => φ (y + w)) :=
      hφ.comp (contDiff_id.add contDiff_const)
    have hcφw : HasCompactSupport (fun y : ℂ => φ (y + w)) :=
      hcφ.comp_homeomorph (Homeomorph.addRight w)
    have ht := integrable_and_integral_truncatedLogKernel_laplacian_test hχ hcχ hχone hφw hcφw
    calc
      _ = -φ w + ∫ y : ℂ, φ (y + w) * cutoffLogError χ y := by
        simpa only [laplacian_translate, zero_add] using ht.2.2
      _ = _ := by
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  change (∫ z : ℂ, Laplacian.laplacian φ z •
    (truncatedLogKernel χ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z) = _
  rw [hp.2.2]
  calc
    _ = ∫ w : ℂ, -(φ w • f w) +
        (∫ y : ℂ, cutoffLogError χ y * φ (y + w)) • f w := by
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by
        dsimp only
        rw [hshift, add_smul, neg_smul]
    _ = -(∫ w : ℂ, φ w • f w) +
        ∫ w : ℂ, (∫ y : ℂ, cutoffLogError χ y * φ (y + w)) • f w := by
      rw [integral_add hneg he.2.1, integral_neg]
    _ = -(∫ w : ℂ, φ w • f w) +
        ∫ z : ℂ, φ z • (cutoffLogError χ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z := by
      rw [he.2.2]
    _ = _ := by
      simp only [smul_add, smul_neg]
      rw [integral_add hneg he.1, integral_neg]

theorem contDiff_two_cutoffLogPotential
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hχone : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ))
    {f : ℂ → F} (hcf : HasCompactSupport f) {α K : ℝ≥0}
    (hf : HolderWith K α f) (hα : 0 < α) (hα1 : α ≤ 1) :
    ContDiff ℝ 2 (cutoffLogPotential χ f) := by
  have hfc := hf.continuous hα
  have hk := integrable_truncatedLogKernel (hχ.of_le (by simp)) hcχ
  have hv : Continuous (cutoffLogPotential χ f) :=
    hcf.continuous_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) hk.locallyIntegrable hfc
  have hcv : HasCompactSupport (cutoffLogPotential χ f) :=
    (hasCompactSupport_truncatedLogKernel hcχ).convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hcf
  let e : ℂ → F := cutoffLogError χ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have he : ContDiff ℝ ∞ e := (hasCompactSupport_cutoffLogError hcχ).contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_cutoffLogError hχ hχone) hfc.locallyIntegrable
  have hce : HasCompactSupport e := (hasCompactSupport_cutoffLogError hcχ).convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) hcf
  obtain ⟨M, L, hM, hHe⟩ := Schauder.exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    (he.of_le (by simp)) hce hα1
  obtain ⟨B, hB⟩ := hcf.exists_bound_of_continuous hfc
  have hbound : ∀ z : ℂ, ‖-f z + e z‖ ≤ B + M := by
    intro z
    exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add (hB z) (hM z))
  have hHolder : HolderWith (L + K) α (fun z : ℂ => -f z + e z) := by
    have hh : HolderWith (L + K) α (fun z : ℂ => e z - f z) :=
      Schauder.holderWith_sub hHe hf
    simpa only [sub_eq_add_neg, add_comm] using hh
  exact contDiff_two_of_holder_weak_laplacian hv hcv hbound
    (fun φ hφ hcφ => weak_laplacian_cutoffLogPotential hχ hcχ hχone hfc hcf φ hφ hcφ)
    hα hHolder

theorem exists_cutoff_contDiff_two_potential
    {f : ℂ → F} (hcf : HasCompactSupport f) {α K : ℝ≥0}
    (hf : HolderWith K α f) (hα : 0 < α) (hα1 : α ≤ 1) {L : ℝ} (hL : 0 < L) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ)) ∧
      (∀ z : ℂ, ‖z‖ ≤ L → χ z = 1) ∧ ContDiff ℝ 2 (cutoffLogPotential χ f) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨L, 2 * L, hL, by linarith⟩
  have hone : (χ : ℂ → ℝ) =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ) := χ.eventuallyEq_one
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, hone, ?_, ?_⟩
  · intro z hz
    exact χ.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right, χ] using hz)
  · exact contDiff_two_cutoffLogPotential χ.contDiff χ.hasCompactSupport hone hcf hf hα hα1

end Banach

end DifferentialGeometry.Analysis

end CutoffPoissonSource
