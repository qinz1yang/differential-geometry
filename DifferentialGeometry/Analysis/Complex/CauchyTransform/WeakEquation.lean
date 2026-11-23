module

public import Mathlib.MeasureTheory.Integral.Prod
public import DifferentialGeometry.Analysis.Complex.CauchyTransform.Disk
public import DifferentialGeometry.Analysis.Integration.PolarDisk
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

section CauchyTransformFundamentalSolution


set_option autoImplicit false

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private def realTestDbar (φ : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2

private theorem locallyIntegrable_cauchyKernel_zero :
    LocallyIntegrable (fun z : ℂ => ((Real.pi : ℂ) * z)⁻¹) := by
  apply locallyIntegrable_of_norm_le_rpow
    (C := Real.pi⁻¹) (α := 1)
    (by norm_num [Complex.finrank_real_complex])
    (by norm_num [Complex.finrank_real_complex])
  · exact Eventually.of_forall fun z => by
      simp only [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Real.rpow_neg_one, mul_inv_rev, mul_comm, le_refl]
  · exact (measurable_const.mul measurable_id).inv.aestronglyMeasurable

theorem locallyIntegrable_cauchyKernel (w : ℂ) :
    LocallyIntegrable (fun z : ℂ => ((Real.pi : ℂ) * (z - w))⁻¹) := by
  rw [locallyIntegrable_iff]
  intro s hs
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight (-w)
  have hm : MeasurePreserving e volume volume :=
    measurePreserving_add_right volume (-w)
  have hi := locallyIntegrable_cauchyKernel_zero.integrableOn_isCompact
    (hs.image e.continuous)
  have h := (hm.integrableOn_comp_preimage e.measurableEmbedding).mpr hi
  rw [Set.preimage_image_eq _ e.injective] at h
  simpa only [Function.comp_def, e, Homeomorph.coe_addRight, sub_eq_add_neg] using h

private theorem continuous_realTestDbar {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (realTestDbar φ) := by
  have hd := hφ.continuous_fderiv (by norm_num)
  exact ((Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)).add
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)))).div_const 2

private theorem compactSupport_realTestDbar {φ : ℂ → ℝ}
    (hc : HasCompactSupport φ) : HasCompactSupport (realTestDbar φ) := by
  apply HasCompactSupport.intro hc.isCompact
  intro z hz
  simp only [realTestDbar, fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply,
    Complex.ofReal_zero, mul_zero, add_zero, zero_div]

private theorem integrable_kernel_realTestDbar {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (w : ℂ) :
    Integrable (fun z : ℂ => ((Real.pi : ℂ) * (z - w))⁻¹ * realTestDbar φ z) := by
  exact (locallyIntegrable_cauchyKernel w).integrable_smul_right_of_hasCompactSupport
    (continuous_realTestDbar hφ) (compactSupport_realTestDbar hc)

private def radialTest (φ : ℂ → ℝ) (r θ : ℝ) : ℝ :=
  fderiv ℝ φ (circleMap 0 r θ) (circleMap 0 1 θ)

private def angularTest (φ : ℂ → ℝ) (r θ : ℝ) : ℝ :=
  fderiv ℝ φ (circleMap 0 r θ) (Complex.I * circleMap 0 1 θ)

private theorem continuous_radialTest {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun q : ℝ × ℝ => radialTest φ q.1 q.2) := by
  have hp : Continuous (fun q : ℝ × ℝ => circleMap 0 q.1 q.2) := by
    unfold circleMap
    fun_prop
  have hu : Continuous (fun q : ℝ × ℝ => circleMap 0 1 q.2) := by
    fun_prop
  exact ((hφ.continuous_fderiv (by norm_num)).comp hp).clm_apply hu

private theorem continuous_angularTest {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun q : ℝ × ℝ => angularTest φ q.1 q.2) := by
  have hp : Continuous (fun q : ℝ × ℝ => circleMap 0 q.1 q.2) := by
    unfold circleMap
    fun_prop
  have hu : Continuous (fun q : ℝ × ℝ => Complex.I * circleMap 0 1 q.2) := by
    fun_prop
  exact ((hφ.continuous_fderiv (by norm_num)).comp hp).clm_apply hu

private theorem circleMap_eq_smul_unit (r θ : ℝ) :
    circleMap 0 r θ = r • circleMap 0 1 θ := by
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.real_smul]

private theorem hasDerivAt_radialTest {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => φ (circleMap 0 s θ)) (radialTest φ r θ) r := by
  have hp : HasDerivAt (fun s : ℝ => circleMap 0 s θ) (circleMap 0 1 θ) r := by
    rw [show (fun s : ℝ => circleMap 0 s θ) = (fun s : ℝ => s • circleMap 0 1 θ)
      from funext fun s => circleMap_eq_smul_unit s θ]
    simpa only [one_smul, id_eq] using
      (hasDerivAt_id r).smul_const (circleMap 0 1 θ)
  exact (hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r hp

private theorem hasDerivAt_angularTest {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => φ (circleMap 0 r t)) (r * angularTest φ r θ) θ := by
  have h := (hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_circleMap 0 r θ)
  have hvec : circleMap 0 r θ * Complex.I = r • (Complex.I * circleMap 0 1 θ) := by
    rw [circleMap_eq_smul_unit r θ, smul_mul_assoc, mul_comm (circleMap 0 1 θ) Complex.I]
  have he : fderiv ℝ φ (circleMap 0 r θ) (circleMap 0 r θ * Complex.I) =
      r * angularTest φ r θ := by
    rw [hvec, map_smul]
    rfl
  exact he ▸ h

private theorem integral_Ioo_eq_interval {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} (hab : a ≤ b) (f : ℝ → F) :
    (∫ x in Ioo a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private theorem integral_angularTest_eq_zero {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) {r : ℝ} (hr : 0 < r) :
    (∫ θ in Ioo (-Real.pi) Real.pi, angularTest φ r θ) = 0 := by
  have hcont : Continuous (fun θ : ℝ => angularTest φ r θ) :=
    (continuous_angularTest hφ).comp (continuous_const.prodMk continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hasDerivAt_angularTest hφ r θ)
    ((continuous_const.mul hcont).intervalIntegrable (-Real.pi) Real.pi)
  rw [intervalIntegral.integral_const_mul] at h
  have he : circleMap 0 r Real.pi = circleMap 0 r (-Real.pi) := by
    simp [circleMap, Complex.exp_mul_I]
  rw [he, sub_self] at h
  rw [integral_Ioo_eq_interval (by linarith [Real.pi_pos])]
  exact (mul_eq_zero.mp h).resolve_left hr.ne'

private theorem realLinear_apply_complex (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    (L z : ℂ) = (z.re : ℂ) * (L (1 : ℂ) : ℂ) +
      (z.im : ℂ) * (L Complex.I : ℂ) := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]

private theorem realLinear_rotation (L : ℂ →L[ℝ] ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    u * ((L u : ℂ) + Complex.I * (L (Complex.I * u) : ℂ)) =
      (L (1 : ℂ) : ℂ) + Complex.I * (L Complex.I : ℂ) := by
  have hs : u.re ^ 2 + u.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, pow_two, hu] using
      (Complex.normSq_eq_norm_sq u)
  calc
    _ = ((u.re ^ 2 + u.im ^ 2 : ℝ) : ℂ) *
        ((L (1 : ℂ) : ℂ) + Complex.I * (L Complex.I : ℂ)) := by
      rw [realLinear_apply_complex L u, realLinear_apply_complex L (Complex.I * u)]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, mul_zero, zero_add, add_zero, one_mul, sub_zero, zero_sub]
      · ring
      · ring
    _ = _ := by rw [hs, Complex.ofReal_one, one_mul]

private theorem polar_kernel_identity (φ : ℂ → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r • (((Real.pi : ℂ) * circleMap 0 r θ)⁻¹ * realTestDbar φ (circleMap 0 r θ)) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ((radialTest φ r θ : ℂ) + Complex.I * (angularTest φ r θ : ℂ)) := by
  have hu : ‖circleMap 0 1 θ‖ = 1 := by simp only [norm_circleMap_zero, abs_one]
  have hrot := realLinear_rotation (fderiv ℝ φ (circleMap 0 r θ)) hu
  have hur : circleMap 0 1 θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden : ((Real.pi : ℂ) * circleMap 0 r θ)⁻¹ =
      ((Real.pi : ℂ) * ((r : ℂ) * circleMap 0 1 θ))⁻¹ := by
    rw [circleMap_eq_smul_unit r θ, Complex.real_smul]
  unfold realTestDbar radialTest angularTest
  rw [← hrot, hden]
  simp only [Complex.real_smul]
  field_simp [hr', hpi, hur]

private theorem integral_kernel_realTestDbar_zero {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ z : ℂ, ((Real.pi : ℂ) * z)⁻¹ * realTestDbar φ z) = -(φ 0 : ℂ) := by
  obtain ⟨R, hR, hs⟩ := hc.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hout (z : ℂ) (hz : R ≤ ‖z‖) : z ∉ tsupport φ := by
    intro hm
    have hlt : ‖z‖ < R := by simpa only [mem_ball_zero_iff] using hs hm
    exact (not_lt_of_ge hz) hlt
  have hi : Integrable (fun z : ℂ => ((Real.pi : ℂ) * z)⁻¹ * realTestDbar φ z) := by
    simpa only [sub_zero] using integrable_kernel_realTestDbar hφ hc 0
  have hball : (∫ z : ℂ, ((Real.pi : ℂ) * z)⁻¹ * realTestDbar φ z) =
      ∫ z in ball (0 : ℂ) R, ((Real.pi : ℂ) * z)⁻¹ * realTestDbar φ z := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnot := hout z (le_of_not_gt (by simpa only [mem_ball_zero_iff] using hz))
    simp only [realTestDbar, fderiv_of_notMem_tsupport ℝ hnot, _root_.zero_apply,
      Complex.ofReal_zero, mul_zero, add_zero, zero_div]
  have hP := continuous_radialTest hφ
  have hQ := continuous_angularTest hφ
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hradial (θ : ℝ) : (∫ r in (0 : ℝ)..R, radialTest φ r θ) = -φ 0 := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_radialTest hφ r θ)
      ((hP.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 R)
    have hz : circleMap 0 R θ ∉ tsupport φ :=
      hout _ (by rw [norm_circleMap_zero, abs_of_pos hR])
    rw [image_eq_zero_of_notMem_tsupport hz] at hh
    simpa only [circleMap, Complex.ofReal_zero,
      zero_mul, zero_add, zero_sub] using hh
  have hswap :
      (∫ r in Ioo (0 : ℝ) R, ∫ θ in Ioo (-Real.pi) Real.pi, radialTest φ r θ) =
        ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioo (0 : ℝ) R, radialTest φ r θ := by
    simp_rw [integral_Ioo_eq_interval hR.le, integral_Ioo_eq_interval hpi]
    apply intervalIntegral_intervalIntegral_swap
    have hj := hP.continuousOn.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ)))
      (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi))
    apply hj.mono_set
    simp only [uIoc_of_le hR.le, uIoc_of_le hpi]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hdouble :
      (∫ r in Ioo (0 : ℝ) R, ∫ θ in Ioo (-Real.pi) Real.pi, radialTest φ r θ) =
        -(2 * Real.pi) * φ 0 := by
    rw [hswap]
    simp_rw [integral_Ioo_eq_interval hR.le, hradial]
    rw [integral_Ioo_eq_interval hpi, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hcircle (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) R) :
      r • (∫ θ in Ioo (-Real.pi) Real.pi,
        ((Real.pi : ℂ) * circleMap 0 r θ)⁻¹ * realTestDbar φ (circleMap 0 r θ)) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ((∫ θ in Ioo (-Real.pi) Real.pi, radialTest φ r θ : ℝ) : ℂ) := by
    rw [← integral_smul]
    simp_rw [polar_kernel_identity φ hr.1]
    rw [integral_const_mul]
    have hiP : IntegrableOn (fun θ : ℝ => (radialTest φ r θ : ℂ))
        (Icc (-Real.pi) Real.pi) volume :=
      (Complex.continuous_ofReal.comp
        (hP.comp (continuous_const.prodMk continuous_id))).integrableOn_Icc
    have hiQ : IntegrableOn (fun θ : ℝ => Complex.I * (angularTest φ r θ : ℂ))
        (Icc (-Real.pi) Real.pi) volume :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (hQ.comp (continuous_const.prodMk continuous_id)))).integrableOn_Icc
    rw [integral_add (hiP.mono_set Ioo_subset_Icc_self)
      (hiQ.mono_set Ioo_subset_Icc_self), integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal,
      integral_angularTest_eq_zero hφ hr.1, Complex.ofReal_zero, mul_zero, add_zero]
  rw [hball, integral_ball_zero_eq_integral_circle hi.integrableOn]
  rw [setIntegral_congr_fun measurableSet_Ioo hcircle, integral_const_mul,
    integral_complex_ofReal, hdouble]
  push_cast
  field_simp [Real.pi_ne_zero]

theorem integrable_and_integral_cauchyKernel_mul_realTestDbar
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (w : ℂ) :
    Integrable (fun z : ℂ => ((Real.pi : ℂ) * (z - w))⁻¹ *
      (((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2)) ∧
    (∫ z : ℂ, ((Real.pi : ℂ) * (z - w))⁻¹ *
      (((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2)) =
        -(φ w : ℂ) := by
  refine ⟨integrable_kernel_realTestDbar hφ hc w, ?_⟩
  let ψ : ℂ → ℝ := fun z => φ (z + w)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addRight w)
  have h := integral_kernel_realTestDbar_zero hψ hcψ
  have hd (z : ℂ) : realTestDbar ψ z = realTestDbar φ (z + w) := by
    simp only [realTestDbar, ψ, fderiv_comp_add_right]
  rw [show ψ 0 = φ w by simp only [ψ, zero_add]] at h
  change (∫ z : ℂ, ((Real.pi : ℂ) * (z - w))⁻¹ * realTestDbar φ z) = _
  rw [← integral_add_right_eq_self
    (fun z : ℂ => ((Real.pi : ℂ) * (z - w))⁻¹ * realTestDbar φ z) w]
  simpa only [add_sub_cancel_right, hd] using h

end DifferentialGeometry.Analysis
end
end CauchyTransformFundamentalSolution


set_option autoImplicit false

noncomputable section

open Set Filter Metric MeasureTheory DifferentialGeometry.Analysis
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def ambientCauchyIntegral {a : ℂ} {R : ℝ} (f : C(closedBall a R, F)) (z : ℂ) : F :=
  (Real.pi : ℂ)⁻¹ • ∫ w : closedBall a R, (z - (w : ℂ))⁻¹ • f w
    ∂(volume.comap ((↑) : closedBall a R → ℂ))

omit [CompleteSpace F] in
theorem ambientCauchyIntegral_eq_diskCauchyTransform {a : ℂ} {R : ℝ} (hR : 0 < R)
    (f : C(closedBall a R, F)) (z : closedBall a R) :
    ambientCauchyIntegral f z = diskCauchyTransform a R hR f z :=
  (diskCauchyTransform_apply a R hR f z).symm

private def testDbar (φ : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2

private theorem continuous_testDbar {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (testDbar φ) := by
  have hd := hφ.continuous_fderiv (by norm_num)
  exact ((Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)).add
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)))).div_const 2

private theorem compactSupport_testDbar {φ : ℂ → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (testDbar φ) := by
  apply HasCompactSupport.intro hc.isCompact
  intro z hz
  simp only [testDbar, fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply,
    Complex.ofReal_zero, mul_zero, add_zero, zero_div]

private theorem testDbar_eq_zero_outside_disk {a : ℂ} {R : ℝ} {φ : ℂ → ℝ}
    (hs : tsupport φ ⊆ ball a R) {z : ℂ} (hz : z ∉ closedBall a R) :
    testDbar φ z = 0 := by
  have hn : z ∉ tsupport φ := fun hm => hz (ball_subset_closedBall (hs hm))
  simp only [testDbar, fderiv_of_notMem_tsupport ℝ hn, _root_.zero_apply,
    Complex.ofReal_zero, mul_zero, add_zero, zero_div]

private theorem translated_kernel_norm_bound {a : ℂ} {R : ℝ} (w : closedBall a R) :
    (∫ z in closedBall a R, ‖((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹‖) ≤
      ∫ z in closedBall (0 : ℂ) (2 * R), ‖((Real.pi : ℂ) * z)⁻¹‖ := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight (-(w : ℂ))
  have hm : MeasurePreserving e volume volume :=
    measurePreserving_add_right volume (-(w : ℂ))
  have hpre : e ⁻¹' closedBall (0 : ℂ) (2 * R) = closedBall (w : ℂ) (2 * R) := by
    ext z
    simp only [mem_preimage, mem_closedBall, dist_eq_norm,
      e, Homeomorph.coe_addRight, sub_eq_add_neg, neg_zero, add_zero]
  have hi : IntegrableOn (fun z : ℂ => ‖((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹‖)
      (closedBall (w : ℂ) (2 * R)) :=
    (locallyIntegrable_cauchyKernel (w : ℂ)).integrableOn_isCompact
      (isCompact_closedBall _ _) |>.norm
  have hsub : closedBall a R ⊆ closedBall (w : ℂ) (2 * R) := by
    intro z hz
    apply (dist_triangle z a w).trans
    have hw : dist a (w : ℂ) ≤ R := by
      simpa only [mem_closedBall, dist_comm] using w.property
    linarith [show dist z a ≤ R from hz]
  calc
    _ ≤ ∫ z in closedBall (w : ℂ) (2 * R), ‖((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹‖ :=
      setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall hsub)
    _ = _ := by
      have h := hm.setIntegral_preimage_emb e.measurableEmbedding
        (fun z : ℂ => ‖((Real.pi : ℂ) * z)⁻¹‖) (closedBall (0 : ℂ) (2 * R))
      change (∫ z in e ⁻¹' closedBall (0 : ℂ) (2 * R),
        ‖((Real.pi : ℂ) * e z)⁻¹‖) = _ at h
      rw [hpre] at h
      simpa only [e, Homeomorph.coe_addRight, sub_eq_add_neg] using h

omit [CompleteSpace F] in
private theorem integrable_joint_test_kernel {a : ℂ} {R : ℝ}
    (f : C(closedBall a R, F)) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball a R) :
    Integrable (fun q : closedBall a R × ℂ =>
      (testDbar φ q.2 * ((Real.pi : ℂ) * (q.2 - (q.1 : ℂ)))⁻¹) • f q.1)
      ((volume.comap ((↑) : closedBall a R → ℂ)).prod volume) := by
  let μ : Measure (closedBall a R) := volume.comap ((↑) : closedBall a R → ℂ)
  have : IsFiniteMeasureOnCompacts μ :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet)
  let J (w : closedBall a R) (z : ℂ) :=
    (testDbar φ z * ((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹) • f w
  have hD := continuous_testDbar hφ
  have hcD := compactSupport_testDbar hc
  obtain ⟨C, hC, hbound⟩ := (hcD.isCompact_range hD).isBounded.exists_pos_norm_lt
  have hDnorm (z : ℂ) : ‖testDbar φ z‖ ≤ C := (hbound _ ⟨z, rfl⟩).le
  let B : ℝ := ∫ z in closedBall (0 : ℂ) (2 * R), ‖((Real.pi : ℂ) * z)⁻¹‖
  have hmeas : AEStronglyMeasurable (Function.uncurry J) (μ.prod volume) := by
    have hk : Measurable (fun q : closedBall a R × ℂ =>
        ((Real.pi : ℂ) * (q.2 - (q.1 : ℂ)))⁻¹) :=
      (measurable_const.mul
        (measurable_snd.sub (measurable_subtype_coe.comp measurable_fst))).inv
    exact ((hD.comp continuous_snd).aestronglyMeasurable.mul
      hk.aestronglyMeasurable).smul (f.continuous.comp continuous_fst).aestronglyMeasurable
  have hfiber (w : closedBall a R) : Integrable (J w) := by
    have hi := (integrable_and_integral_cauchyKernel_mul_realTestDbar hφ hc (w : ℂ)).1
    have hscalar : Integrable (fun z : ℂ =>
        testDbar φ z * ((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹) := by
      simpa only [testDbar, mul_comm] using hi
    exact hscalar.smul_const (f w)
  have hfiberBound (w : closedBall a R) : (∫ z : ℂ, ‖J w z‖) ≤ C * ‖f‖ * B := by
    let major (z : ℂ) := (closedBall a R).indicator
      (fun z => (C * ‖f‖) * ‖((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹‖) z
    have him : Integrable major := by
      apply (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      exact (((locallyIntegrable_cauchyKernel (w : ℂ)).integrableOn_isCompact
        (isCompact_closedBall a R)).norm).const_mul (C * ‖f‖)
    have hpoint (z : ℂ) : ‖J w z‖ ≤ major z := by
      by_cases hz : z ∈ closedBall a R
      · rw [show major z = (C * ‖f‖) * ‖((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹‖ from
          indicator_of_mem hz _]
        dsimp only [J]
        rw [norm_smul, norm_mul]
        calc
          _ ≤ (C * ‖((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹‖) * ‖f‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hDnorm z) (norm_nonneg _))
              (f.norm_coe_le_norm w) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · simp only [J, testDbar_eq_zero_outside_disk hs hz, zero_mul, zero_smul,
          norm_zero, major, indicator_of_notMem hz, le_refl]
    calc
      _ ≤ ∫ z : ℂ, major z := integral_mono_ae (hfiber w).norm him
        (Eventually.of_forall hpoint)
      _ = (C * ‖f‖) * ∫ z in closedBall a R, ‖((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹‖ := by
        rw [show major = (closedBall a R).indicator
          (fun z => (C * ‖f‖) * ‖((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹‖) from rfl,
          integral_indicator isClosed_closedBall.measurableSet, integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (translated_kernel_norm_bound w) (by positivity)
  apply (integrable_prod_iff hmeas).mpr
  refine ⟨Eventually.of_forall hfiber, ?_⟩
  apply (integrable_const (C * ‖f‖ * B)).mono'
    hmeas.norm.integral_prod_right'
  exact Eventually.of_forall fun w => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hfiberBound w

theorem integrable_and_weak_equation_ambientCauchyIntegral
    {a : ℂ} {R : ℝ} (f : C(closedBall a R, F))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball a R) :
    Integrable (fun z : ℂ =>
      (((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2) •
        ambientCauchyIntegral f z) ∧
    (∫ z : ℂ,
      (((fderiv ℝ φ z (1 : ℂ) : ℂ) + Complex.I * (fderiv ℝ φ z Complex.I : ℂ)) / 2) •
        ambientCauchyIntegral f z) =
      -(∫ w : closedBall a R, (φ (w : ℂ) : ℂ) • f w
        ∂(volume.comap ((↑) : closedBall a R → ℂ))) := by
  let μ : Measure (closedBall a R) := volume.comap ((↑) : closedBall a R → ℂ)
  have : IsFiniteMeasureOnCompacts μ :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet)
  let J (w : closedBall a R) (z : ℂ) :=
    (testDbar φ z * ((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹) • f w
  have hj : Integrable (Function.uncurry J) (μ.prod volume) :=
    integrable_joint_test_kernel f hφ hc hs
  have hinner (z : ℂ) : (∫ w : closedBall a R, J w z ∂μ) =
      testDbar φ z • ambientCauchyIntegral f z := by
    calc
      _ = ∫ w : closedBall a R,
          testDbar φ z • ((Real.pi : ℂ)⁻¹ • ((z - (w : ℂ))⁻¹ • f w)) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun w => by
          simp only [J, mul_inv_rev, smul_smul]
          congr 1
          ring
      _ = _ := by rw [integral_smul, integral_smul]; rfl
  have houter (w : closedBall a R) : (∫ z : ℂ, J w z) = -(φ (w : ℂ) : ℂ) • f w := by
    have h := (integrable_and_integral_cauchyKernel_mul_realTestDbar hφ hc (w : ℂ)).2
    calc
      _ = (∫ z : ℂ, ((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹ * testDbar φ z) • f w := by
        simp only [J, mul_comm (testDbar φ _), integral_smul_const]
      _ = _ := by rw [show (∫ z : ℂ, ((Real.pi : ℂ) * (z - (w : ℂ)))⁻¹ * testDbar φ z) =
        -(φ (w : ℂ) : ℂ) from h]
  refine ⟨hj.integral_prod_right.congr (Eventually.of_forall hinner), ?_⟩
  change (∫ z : ℂ, testDbar φ z • ambientCauchyIntegral f z) = _
  calc
    _ = ∫ z : ℂ, ∫ w : closedBall a R, J w z ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z => (hinner z).symm)
    _ = ∫ w : closedBall a R, (∫ z : ℂ, J w z) ∂μ := (integral_integral_swap hj).symm
    _ = ∫ w : closedBall a R, -(φ (w : ℂ) : ℂ) • f w ∂μ :=
      integral_congr_ae (Eventually.of_forall houter)
    _ = _ := by simp only [neg_smul, integral_neg, μ]

theorem integrable_joint_cauchyKernel_mul_realTestDbar {a : ℂ} {R : ℝ}
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball a R) :
    Integrable (fun q : closedBall a R × ℂ =>
      (((fderiv ℝ φ q.2 (1 : ℂ) : ℂ) +
        Complex.I * (fderiv ℝ φ q.2 Complex.I : ℂ)) / 2) *
        ((Real.pi : ℂ) * (q.2 - (q.1 : ℂ)))⁻¹)
      ((volume.comap ((↑) : closedBall a R → ℂ)).prod volume) := by
  simpa only [testDbar, ContinuousMap.const_apply, smul_eq_mul, mul_one] using
    (integrable_joint_test_kernel (ContinuousMap.const (closedBall a R) (1 : ℂ)) hφ hc hs)

end DifferentialGeometry.Analysis
