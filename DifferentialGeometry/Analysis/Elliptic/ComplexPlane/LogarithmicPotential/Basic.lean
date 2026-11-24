module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import DifferentialGeometry.Analysis.Calculus.LogNorm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.GreenIdentity
public import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple
public import Mathlib.Analysis.Complex.Harmonic.Analytic

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology Convolution ContDiff

namespace DifferentialGeometry.Analysis

theorem abs_log_le_self_add_inv {r : ℝ} (hr : 0 ≤ r) : |Real.log r| ≤ r + r⁻¹ := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have h₁ := Real.log_le_sub_one_of_pos hr
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h₂
  apply abs_le.mpr
  constructor <;> linarith [inv_pos.mpr hr]

theorem locallyIntegrable_log_norm_complex :
    LocallyIntegrable (fun z : ℂ => Real.log ‖z‖) volume := by
  have hinv : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by simp [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex])
    · exact Eventually.of_forall fun z => by simp [Real.rpow_neg_one]
    · fun_prop
  have hnorm : LocallyIntegrable (fun z : ℂ => ‖z‖) volume := continuous_norm.locallyIntegrable
  rw [locallyIntegrable_iff] at hinv hnorm ⊢
  intro K hK
  apply ((hnorm K hK).add (hinv K hK)).mono'
  · exact (Real.measurable_log.comp measurable_norm).aestronglyMeasurable
  · exact Eventually.of_forall fun z => by
      change |Real.log ‖z‖| ≤ ‖z‖ + ‖z‖⁻¹
      exact abs_log_le_self_add_inv (norm_nonneg z)

def logarithmicPotential (κ : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ w : ℂ, κ w * Real.log ‖z - w‖

theorem contDiff_logarithmicPotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ (logarithmicPotential κ) := by
  have h := hc.contDiff_convolution_left (μ := (volume : Measure ℂ))
    (ContinuousLinearMap.mul ℝ ℝ) hκ
    locallyIntegrable_log_norm_complex
  exact contDiff_const.mul h

end DifferentialGeometry.Analysis

section FundamentalSolutionSource

noncomputable section

open Set Filter InnerProductSpace Complex MeasureTheory
open scoped Topology RealInnerProductSpace Interval

namespace DifferentialGeometry.Analysis

theorem hasFDerivAt_log_norm_complex {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun x : ℂ => Real.log ‖x‖)
      ((‖z‖ ^ 2)⁻¹ • innerSL ℝ z) z :=
  hasFDerivAt_log_norm hz

theorem harmonicAt_log_norm_complex {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (fun x : ℂ => Real.log ‖x‖) z := by
  exact (show AnalyticAt ℂ (fun x : ℂ => x) z by fun_prop).harmonicAt_log_norm hz

theorem laplacian_log_norm_complex {z : ℂ} (hz : z ≠ 0) :
    (Laplacian.laplacian (fun x : ℂ => Real.log ‖x‖)) z = 0 := by
  exact (harmonicAt_log_norm_complex hz).2.self_of_nhds

theorem tendsto_self_mul_log_nhds_zero :
    Tendsto (fun r : ℝ => r * Real.log r) (𝓝 0) (𝓝 0) := by
  simpa using Real.continuous_mul_log.tendsto 0

theorem hasDerivAt_log_norm_circleMap_radius {r θ : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => Real.log ‖circleMap 0 s θ‖) r⁻¹ r := by
  have hw : ‖Complex.exp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hder : HasDerivAt (fun s : ℝ => circleMap 0 s θ) (Complex.exp (θ * I)) r := by
    simpa only [circleMap_zero, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Complex.exp (θ * I))
  have hne : circleMap 0 r θ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_circleMap_zero, abs_of_pos hr]
    exact hr.ne'
  have h' : HasDerivAt (fun s : ℝ => Real.log ‖circleMap 0 s θ‖)
      (((‖circleMap 0 r θ‖ ^ 2)⁻¹ : ℝ) * inner ℝ (circleMap 0 r θ)
        (Complex.exp (θ * I))) r := by
    simpa only [Function.comp_def, smul_apply, innerSL_apply_apply, smul_eq_mul,
      ContinuousLinearMap.compSL_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hasFDerivAt_log_norm hne).comp r hder.hasFDerivAt).hasDerivAt
  have hval : ((‖circleMap 0 r θ‖ ^ 2)⁻¹ : ℝ) *
      inner ℝ (circleMap 0 r θ) (Complex.exp (θ * I)) = r⁻¹ := by
    rw [circleMap_zero, ← Complex.real_smul, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw]
    field_simp [hr.ne']
  rw [hval] at h'
  exact h'

theorem disk_log_circle_radial_flux {r : ℝ} (hr : 0 < r) :
    ∫ θ in 0..2 * Real.pi,
      r * deriv (fun s : ℝ => Real.log ‖circleMap 0 s θ‖) r = 2 * Real.pi := by
  have hd (θ : ℝ) : deriv (fun s : ℝ => Real.log ‖circleMap 0 s θ‖) r = r⁻¹ :=
    (hasDerivAt_log_norm_circleMap_radius hr).deriv
  simp_rw [hd]
  rw [mul_inv_cancel₀ (ne_of_gt hr)]
  simp

theorem tendsto_circleMap_intervalIntegral_nhds_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℂ → E) (hf : Continuous f) :
    Tendsto (fun r : ℝ => ∫ θ in 0..2 * Real.pi, f (circleMap 0 r θ))
      (nhds 0) (nhds ((2 * Real.pi) • f 0)) := by
  have hjoint : Continuous (fun q : ℝ × ℝ => f (circleMap 0 q.1 q.2)) := by
    apply hf.comp
    unfold circleMap
    fun_prop
  have hc : Continuous (fun r : ℝ =>
      ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), f (circleMap 0 r θ)) :=
    continuous_parametric_integral_of_continuous hjoint isCompact_Icc
  have hle : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have heq (r : ℝ) :
      (∫ θ in 0..2 * Real.pi, f (circleMap 0 r θ)) =
        ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), f (circleMap 0 r θ) := by
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))
  have hzero : (∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), f (circleMap 0 0 θ)) =
      (2 * Real.pi) • f 0 := by
    simp [circleMap, hle]
  rw [← hzero]
  exact (hc.tendsto 0).congr' (Eventually.of_forall fun r => (heq r).symm)

theorem tendsto_disk_log_radial_flux_mul_nhdsGT_zero
    (f : ℂ → ℝ) (hf : Continuous f) :
    Tendsto (fun r : ℝ => ∫ θ in 0..2 * Real.pi,
      (r * deriv (fun s : ℝ => Real.log ‖circleMap 0 s θ‖) r) *
        f (circleMap 0 r θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * Real.pi) * f 0)) := by
  have hbase : Tendsto (fun r : ℝ => ∫ θ in 0..2 * Real.pi, f (circleMap 0 r θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * Real.pi) * f 0)) := by
    simpa only [smul_eq_mul] using (tendsto_circleMap_intervalIntegral_nhds_zero f hf).mono_left
      (show nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 from inf_le_left)
  apply hbase.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrpos : 0 < r := hr
  have hd (θ : ℝ) : deriv (fun s : ℝ => Real.log ‖circleMap 0 s θ‖) r = r⁻¹ :=
    (hasDerivAt_log_norm_circleMap_radius hrpos).deriv
  apply intervalIntegral.integral_congr
  intro θ _
  change f (circleMap 0 r θ) =
    r * deriv (fun s : ℝ => Real.log ‖circleMap 0 s θ‖) r * f (circleMap 0 r θ)
  rw [hd, mul_inv_cancel₀ (ne_of_gt hrpos), one_mul]

end DifferentialGeometry.Analysis

end

end FundamentalSolutionSource

section DistributionSource

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem continuous_laplacian_complex {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Laplacian.laplacian f) := by
  have he : Laplacian.laplacian f = fun z => fderiv ℝ (fderiv ℝ f) z 1 1 +
      fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I :=
    funext (laplacian_complex_eq_fderiv f)
  rw [he]
  have h := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact ((h.clm_apply continuous_const).clm_apply continuous_const).add
    ((h.clm_apply continuous_const).clm_apply continuous_const)

theorem integrable_log_norm_mul_laplacian {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    Integrable (fun z => Real.log ‖z‖ * Laplacian.laplacian f z) := by
  exact locallyIntegrable_log_norm_complex.integrable_smul_right_of_hasCompactSupport
    (continuous_laplacian_complex hf)
    (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset f))

private theorem continuous_angular_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E} (hf : Continuous f) :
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

theorem tendsto_polar_circle_integral_zero {f : ℂ → ℝ} (hf : Continuous f) :
    Tendsto (fun r : ℝ => ∫ θ in -Real.pi..Real.pi, f (Complex.polarCoord.symm (r, θ)))
      (𝓝 0) (𝓝 ((2 * Real.pi) * f 0)) := by
  have hcont : Continuous (fun p : ℝ × ℝ => f (Complex.polarCoord.symm p)) := by
    apply hf.comp
    exact Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
  have h := (continuous_angular_integral hcont).tendsto 0
  simpa [two_mul] using h

theorem tendsto_log_polar_test_derivative_zero {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun r : ℝ => r * Real.log r *
      ∫ θ in -Real.pi..Real.pi,
        fderiv ℝ f (Complex.polarCoord.symm (r, θ))
          (Complex.polarCoord.symm (1, θ))) (𝓝 0) (𝓝 0) := by
  have hp : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hunit : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm (1, p.2)) :=
    hp.comp (continuous_const.prodMk continuous_snd)
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hjoint := (hdf.comp hp).clm_apply hunit
  have hlim := (continuous_angular_integral hjoint).tendsto 0
  simpa only [zero_mul, Function.comp_apply] using! tendsto_self_mul_log_nhds_zero.mul hlim

theorem tendsto_integral_annulus_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E} {R : ℝ}
    (hf : IntegrableOn f {z : ℂ | ‖z‖ ≤ R}) :
    Tendsto (fun r : ℝ => ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, f z)
      (𝓝 0) (𝓝 (∫ z in {z : ℂ | ‖z‖ ≤ R}, f z)) := by
  let μ := volume.restrict {z : ℂ | ‖z‖ ≤ R}
  let A (r : ℝ) : Set ℂ := {z | r ≤ ‖z‖}
  have hm (r : ℝ) : MeasurableSet (A r) := measurableSet_le measurable_const measurable_norm
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun r : ℝ => (A r).indicator f z) (𝓝 0) (𝓝 (f z)) := by
    have hz : ∀ᵐ z : ℂ ∂μ, z ≠ 0 := by
      apply ae_restrict_of_ae
      simp [ae_iff]
    filter_upwards [hz] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_nhds (norm_pos_iff.mpr hz)] with r hr
    exact (indicator_of_mem (show z ∈ A r from hr.le) f).symm
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun z => ‖f z‖)
    (Eventually.of_forall fun r => hf.aestronglyMeasurable.indicator (hm r))
    (Eventually.of_forall fun r => Eventually.of_forall fun z => norm_indicator_le_norm_self f z)
    hf.norm hlim
  have he (r : ℝ) : (∫ z, (A r).indicator f z ∂μ) =
      ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, f z := by
    rw [show μ = volume.restrict {z : ℂ | ‖z‖ ≤ R} from rfl, setIntegral_indicator (hm r)]
    have hs : {z : ℂ | ‖z‖ ≤ R} ∩ A r = {z : ℂ | ‖z‖ ∈ Icc r R} := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, A, mem_Icc, and_comm]
    rw [hs]
  simpa only [he] using h

theorem polar_point_eq_smul_unit (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = r • Complex.polarCoord.symm (1, θ) := by
  simp [Complex.polarCoord_symm_apply, Complex.real_smul, mul_add]

theorem fderiv_log_norm_polar_unit {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    fderiv ℝ (fun z : ℂ => Real.log ‖z‖) (Complex.polarCoord.symm (r, θ))
      (Complex.polarCoord.symm (1, θ)) = r⁻¹ := by
  have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  have hz : Complex.polarCoord.symm (r, θ) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hn]
    exact hr.ne'
  rw [(hasFDerivAt_log_norm hz).fderiv]
  simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul,
    polar_point_eq_smul_unit r θ, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Complex.norm_polarCoord_symm, abs_one, one_pow, mul_one, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr]
  field_simp [hr.ne']

theorem greenRadialFlux_log (f : ℂ → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    greenRadialFlux (fun z : ℂ => Real.log ‖z‖) f r θ =
      r * Real.log r * fderiv ℝ f (Complex.polarCoord.symm (r, θ))
        (Complex.polarCoord.symm (1, θ)) - f (Complex.polarCoord.symm (r, θ)) := by
  simp only [greenRadialFlux, Complex.norm_polarCoord_symm, abs_of_pos hr,
    fderiv_log_norm_polar_unit hr]
  field_simp

theorem integral_log_laplacian_annulus {f : ℂ → ℝ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hf : ∀ z, ‖z‖ ∈ Icc r R → ContDiffAt ℝ 2 f z) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, Real.log ‖z‖ * Laplacian.laplacian f z) =
      (∫ θ in -Real.pi..Real.pi, greenRadialFlux (fun z : ℂ => Real.log ‖z‖) f R θ) -
        ∫ θ in -Real.pi..Real.pi, greenRadialFlux (fun z : ℂ => Real.log ‖z‖) f r θ := by
  have hz (z : ℂ) (h : ‖z‖ ∈ Icc r R) : z ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (hr.trans_le h.1))
  have hlog z h : ContDiffAt ℝ 2 (fun z : ℂ => Real.log ‖z‖) z :=
    (contDiffAt_id.norm ℝ (hz z h)).log (norm_ne_zero_iff.mpr (hz z h))
  rw [← integral_green_annulus hr hrR hlog hf]
  apply setIntegral_congr_fun (measurableSet_Icc.preimage continuous_norm.measurable)
  intro z h
  simp only [laplacian_log_norm_complex (hz z h), mul_zero, sub_zero]

theorem tendsto_integral_greenRadialFlux_log_zero {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun r : ℝ => ∫ θ in -Real.pi..Real.pi,
      greenRadialFlux (fun z : ℂ => Real.log ‖z‖) f r θ)
      (𝓝[>] 0) (𝓝 (-((2 * Real.pi) * f 0))) := by
  have h := (tendsto_log_polar_test_derivative_zero hf).sub
    (tendsto_polar_circle_integral_zero hf.continuous)
  simp only [zero_sub] at h
  apply (h.mono_left inf_le_left).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : Continuous (fun θ : ℝ => Complex.polarCoord.symm (r, θ)) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have he : Continuous (fun θ : ℝ => Complex.polarCoord.symm (1, θ)) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hd := ((hf.continuous_fderiv (by norm_num)).comp hp).clm_apply he
  simp_rw [greenRadialFlux_log f hr]
  erw [intervalIntegral.integral_sub
    ((continuous_const.mul hd).intervalIntegrable _ _)
    ((hf.continuous.comp hp).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  rfl

theorem integral_log_norm_mul_laplacian {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    (∫ z : ℂ, Real.log ‖z‖ * Laplacian.laplacian f z) = (2 * Real.pi) * f 0 := by
  obtain ⟨R, hR, hs⟩ := hc.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hout (z : ℂ) (hz : R ≤ ‖z‖) : z ∉ tsupport f := by
    intro h
    have hlt : ‖z‖ < R := by simpa only [mem_ball_zero_iff] using hs h
    exact (not_lt_of_ge hz) hlt
  have hedge (θ : ℝ) : greenRadialFlux (fun z : ℂ => Real.log ‖z‖) f R θ = 0 := by
    have hz : Complex.polarCoord.symm (R, θ) ∉ tsupport f :=
      hout _ (by rw [Complex.norm_polarCoord_symm, abs_of_pos hR])
    simp only [greenRadialFlux]
    rw [fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
    simp
  have hi := integrable_log_norm_mul_laplacian hc hf
  have heq : (∫ z in {z : ℂ | ‖z‖ ≤ R}, Real.log ‖z‖ * Laplacian.laplacian f z) =
      ∫ z : ℂ, Real.log ‖z‖ * Laplacian.laplacian f z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hn : z ∉ tsupport (Laplacian.laplacian f) :=
      fun h => hout z (le_of_not_ge hz) (tsupport_laplacian_subset f h)
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  have hlim := (tendsto_integral_annulus_zero (R := R) hi.integrableOn).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  rw [heq] at hlim
  have hflux := (tendsto_integral_greenRadialFlux_log_zero hf).neg
  simp only [neg_neg] at hflux
  have hgreen : Tendsto (fun r : ℝ => ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
      Real.log ‖z‖ * Laplacian.laplacian f z) (𝓝[>] 0) (𝓝 ((2 * Real.pi) * f 0)) := by
    apply hflux.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hR).filter_mono inf_le_left] with r hr hrR
    rw [integral_log_laplacian_annulus hr hrR.le (fun z _ => hf.contDiffAt)]
    simp only [hedge, intervalIntegral.integral_zero, zero_sub]
  exact tendsto_nhds_unique hlim hgreen

end DifferentialGeometry.Analysis

end

end DistributionSource

section BoundaryBarrierSource

section

noncomputable section

open Set Filter Metric InnerProductSpace
open scoped Topology

namespace DifferentialGeometry.Analysis

private theorem abs_le_of_harmonic_boundary_comparison
    {s : Set ℂ} (hs : IsCompact (closure s)) {u v : ℂ → ℝ}
    (huc : ContinuousOn u (closure s)) (hvc : ContinuousOn v (closure s))
    (hu : HarmonicOnNhd u (interior s)) (hv : HarmonicOnNhd v (interior s))
    (hb : ∀ z ∈ frontier s, |u z| ≤ v z) :
    ∀ z ∈ closure s, |u z| ≤ v z := by
  have hup : ∀ z ∈ closure s, u z - v z ≤ 0 :=
    le_of_laplacian_nonneg_of_le_frontier hs (huc.sub hvc).upperSemicontinuousOn
      (fun z hz => ((hu z hz).sub (hv z hz)).1)
      (fun z hz => by
        have h := ((hu z hz).sub (hv z hz)).2.self_of_nhds
        change Laplacian.laplacian (fun y => u y - v y) z = 0 at h
        exact h.ge)
      (fun z hz => sub_nonpos.mpr ((le_abs_self (u z)).trans (hb z hz)))
  have hlo : ∀ z ∈ closure s, -u z - v z ≤ 0 :=
    le_of_laplacian_nonneg_of_le_frontier hs (huc.neg.sub hvc).upperSemicontinuousOn
      (fun z hz => ((hu z hz).neg.sub (hv z hz)).1)
      (fun z hz => by
        have h := ((hu z hz).neg.sub (hv z hz)).2.self_of_nhds
        change Laplacian.laplacian (fun y => -u y - v y) z = 0 at h
        exact h.ge)
      (fun z hz => sub_nonpos.mpr ((neg_le_abs (u z)).trans (hb z hz)))
  intro z hz
  exact abs_le.mpr ⟨by linarith [hlo z hz], by linarith [hup z hz]⟩

theorem abs_le_logarithmic_boundary_barrier
    {D : Set ℂ} (hD : IsOpen D) {p a : ℂ} {δ ρ gap M : ℝ}
    (hρ : 0 < ρ) (hgap : 0 < gap) (hM : 0 ≤ M) {u : ℂ → ℝ}
    (huc : ContinuousOn u (closure (D ∩ ball p δ)))
    (hu : HarmonicOnNhd u (D ∩ ball p δ))
    (hzero : ∀ z ∈ frontier D ∩ closedBall p δ, u z = 0)
    (hbound : ∀ z ∈ closure D ∩ sphere p δ, |u z| ≤ M)
    (hexterior : ∀ z ∈ closure D ∩ closedBall p δ, ρ ≤ ‖z - a‖)
    (hrim : ∀ z ∈ closure D ∩ sphere p δ, ρ + gap ≤ ‖z - a‖) :
    ∀ z ∈ closure (D ∩ ball p δ),
      |u z| ≤ M / Real.log ((ρ + gap) / ρ) * Real.log (‖z - a‖ / ρ) := by
  let s := D ∩ ball p δ
  let L := Real.log ((ρ + gap) / ρ)
  let C := M / L
  let B : ℂ → ℝ := fun z => C * (Real.log ‖z - a‖ - Real.log ρ)
  have hL : 0 < L := Real.log_pos ((one_lt_div hρ).mpr (by linarith))
  have hC : 0 ≤ C := div_nonneg hM hL.le
  have hsopen : IsOpen s := hD.inter isOpen_ball
  have hscl : closure s ⊆ closure D ∩ closedBall p δ := by
    intro z hz
    exact ⟨closure_mono inter_subset_left hz,
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hz⟩
  have hscompact : IsCompact (closure s) :=
    (isCompact_closedBall p δ).of_isClosed_subset isClosed_closure
      (fun z hz => (hscl hz).2)
  have hnorm (z : ℂ) (hz : z ∈ closure s) : 0 < ‖z - a‖ :=
    hρ.trans_le (hexterior z (hscl hz))
  have hB : HarmonicOnNhd B (closure s) := by
    intro z hz
    have hh : HarmonicAt (fun y : ℂ => Real.log ‖y - a‖) z :=
      (show AnalyticAt ℂ (fun y : ℂ => y - a) z by fun_prop).harmonicAt_log_norm
        (norm_ne_zero_iff.mp (hnorm z hz).ne')
    exact (hh.sub (harmonicAt_const (Real.log ρ))).const_smul (c := C)
  have hBnonneg (z : ℂ) (hz : z ∈ closure s) : 0 ≤ B z := by
    exact mul_nonneg hC (sub_nonneg.mpr
      (Real.log_le_log hρ (hexterior z (hscl hz))))
  have hfront (z : ℂ) (hz : z ∈ frontier s) :
      z ∈ frontier D ∨ z ∈ sphere p δ := by
    rcases frontier_inter_subset D (ball p δ) hz with hzD | hzB
    · exact Or.inl hzD.1
    · exact Or.inr (frontier_ball_subset_sphere hzB.2)
  have hboundary (z : ℂ) (hz : z ∈ frontier s) : |u z| ≤ B z := by
    have hzcl : z ∈ closure s := frontier_subset_closure hz
    rcases hfront z hz with hzD | hzR
    · rw [hzero z ⟨hzD, (hscl hzcl).2⟩, abs_zero]
      exact hBnonneg z hzcl
    · have hzrim : z ∈ closure D ∩ sphere p δ := ⟨(hscl hzcl).1, hzR⟩
      have hlog : L ≤ Real.log ‖z - a‖ - Real.log ρ := by
        dsimp only [L]
        rw [Real.log_div (by positivity : ρ + gap ≠ 0) hρ.ne']
        exact sub_le_sub_right (Real.log_le_log (by linarith) (hrim z hzrim)) _
      have hML : M = C * L := by dsimp [C]; rw [div_mul_cancel₀ _ hL.ne']
      exact (hbound z hzrim).trans (by rw [hML]; exact mul_le_mul_of_nonneg_left hlog hC)
  have hcmp := abs_le_of_harmonic_boundary_comparison hscompact huc hB.continuousOn
    (by simpa only [hsopen.interior_eq] using hu)
    (hB.mono interior_subset_closure) hboundary
  intro z hz
  have hh := hcmp z hz
  simpa only [B, C, L, Real.log_div (hnorm z hz).ne' hρ.ne'] using hh

end DifferentialGeometry.Analysis

end

end

end BoundaryBarrierSource
