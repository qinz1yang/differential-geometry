module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import DifferentialGeometry.Geometry.Neck.CapProfile
public import DifferentialGeometry.Analysis.Calculus.InverseAntiderivative

@[expose] public section



set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open DifferentialGeometry.RicciFlow.StandardCap
open scoped ContDiff Topology
namespace DifferentialGeometry.Geometry.Coordinates

def conformalCoordinate (r : ℝ) : ℝ :=
  Real.sqrt 2 * ∫ t in transitionEnd..r, (warpingFunction t)⁻¹

private theorem conformalCoordinate_eq_antiderivative (r : ℝ) :
    conformalCoordinate r =
      ∫ t in transitionEnd..r, (warpingFunction t / Real.sqrt 2)⁻¹ := by
  rw [conformalCoordinate, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _ht
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs]

private theorem contDiffOn_inv_warpingFunction :
    ContDiffOn ℝ ∞ (fun r => (warpingFunction r)⁻¹) (Ioi 0) :=
  contDiff_warpingFunction.contDiffOn.inv (fun _ hr => (warpingFunction_pos hr).ne')

private theorem intervalIntegrable_inv_warpingFunction {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun r => (warpingFunction r)⁻¹) volume a b :=
  (contDiffOn_inv_warpingFunction.continuousOn.mono
    (fun _ ht => (lt_min ha hb).trans_le ht.1)).intervalIntegrable

theorem hasDerivAt_conformalCoordinate {r : ℝ} (hr : 0 < r) :
    HasDerivAt conformalCoordinate (Real.sqrt 2 / warpingFunction r) r := by
  have hc : ContinuousAt (fun r => (warpingFunction r)⁻¹) r :=
    (contDiffOn_inv_warpingFunction.contDiffAt (isOpen_Ioi.mem_nhds hr)).continuousAt
  change HasDerivAt (fun r => Real.sqrt 2 * ∫ t in transitionEnd..r, (warpingFunction t)⁻¹) _ r
  rw [div_eq_mul_inv]
  exact (intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_inv_warpingFunction transitionEnd_pos hr)
      (contDiff_warpingFunction.continuous.measurable.inv.aestronglyMeasurable.stronglyMeasurableAtFilter)
      hc).const_mul (Real.sqrt 2)

theorem deriv_conformalCoordinate {r : ℝ} (hr : 0 < r) :
    deriv conformalCoordinate r = Real.sqrt 2 / warpingFunction r :=
  (hasDerivAt_conformalCoordinate hr).deriv

theorem contDiffOn_conformalCoordinate : ContDiffOn ℝ ∞ conformalCoordinate (Ioi 0) := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr
  refine ⟨fun r hr => (hasDerivAt_conformalCoordinate hr).differentiableAt.differentiableWithinAt, ?_⟩
  apply ((contDiffOn_const (c := Real.sqrt 2)).mul contDiffOn_inv_warpingFunction).congr
  intro r hr
  simpa only [div_eq_mul_inv] using (deriv_conformalCoordinate hr)

theorem strictMonoOn_conformalCoordinate : StrictMonoOn conformalCoordinate (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) contDiffOn_conformalCoordinate.continuousOn
  intro r hr
  rw [interior_Ioi] at hr
  rw [deriv_conformalCoordinate hr]
  exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (warpingFunction_pos hr)

@[simp] theorem conformalCoordinate_transitionEnd : conformalCoordinate transitionEnd = 0 := by
  simp [conformalCoordinate]

theorem conformalCoordinate_cylindrical {r : ℝ} (hr : transitionEnd ≤ r) :
    conformalCoordinate r = r - transitionEnd := by
  have heq : (∫ t in transitionEnd..r, (warpingFunction t)⁻¹) =
      ∫ t in transitionEnd..r, (Real.sqrt 2)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr] at ht
    change (warpingFunction t)⁻¹ = (Real.sqrt 2)⁻¹
    rw [warpingFunction_eq_sqrt_two ht.1]
  rw [conformalCoordinate, heq, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp

private theorem conformalCoordinate_le_log {r : ℝ} (hr : 0 < r) (hrL : r ≤ transitionEnd) :
    conformalCoordinate r ≤ Real.sqrt 2 * (Real.log r - Real.log transitionEnd) := by
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume r transitionEnd :=
    (continuousOn_inv₀.mono (fun t ht => ne_of_gt ((lt_min hr transitionEnd_pos).trans_le ht.1))).intervalIntegrable
  have hle : (∫ t in r..transitionEnd, t⁻¹) ≤ ∫ t in r..transitionEnd, (warpingFunction t)⁻¹ := by
    apply intervalIntegral.integral_mono_on hrL hi
      (intervalIntegrable_inv_warpingFunction hr transitionEnd_pos)
    intro t ht
    have htpos : 0 < t := hr.trans_le ht.1
    exact (inv_le_inv₀ htpos (warpingFunction_pos htpos)).mpr (warpingFunction_le htpos.le)
  have hlog : (∫ t in r..transitionEnd, t⁻¹) = Real.log transitionEnd - Real.log r := by
    rw [integral_inv_of_pos hr transitionEnd_pos, Real.log_div transitionEnd_pos.ne' hr.ne']
  rw [conformalCoordinate, intervalIntegral.integral_symm]
  rw [hlog] at hle
  have hm := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 2)
  nlinarith

private theorem tendsto_conformalCoordinate_atTop :
    Tendsto conformalCoordinate atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max transitionEnd (b + transitionEnd))] with r hr
  rw [conformalCoordinate_cylindrical ((le_max_left _ _).trans hr)]
  linarith [le_max_right transitionEnd (b + transitionEnd)]

private theorem tendsto_conformalCoordinate_atBot :
    Tendsto conformalCoordinate (𝓝[>] 0) atBot := by
  apply tendsto_atBot.2
  intro b
  have hlog : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  have hIio : Iio transitionEnd ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds transitionEnd_pos)
  filter_upwards [self_mem_nhdsWithin, hIio,
    hlog.eventually (eventually_le_atBot (b / Real.sqrt 2 + Real.log transitionEnd))]
    with r hrpos hrt hle
  have hbound := conformalCoordinate_le_log hrpos hrt.le
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h' : Real.log r - Real.log transitionEnd ≤ b / Real.sqrt 2 := by linarith
  have hmul : Real.sqrt 2 * (Real.log r - Real.log transitionEnd) ≤ b := by
    calc
      Real.sqrt 2 * (Real.log r - Real.log transitionEnd) ≤
          Real.sqrt 2 * (b / Real.sqrt 2) := mul_le_mul_of_nonneg_left h' hs.le
      _ = b := by field_simp
  exact hbound.trans hmul

private theorem exists_conformalRadius :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ StrictMono g ∧ (∀ z, 0 < g z) ∧
      (∀ z, deriv g z = warpingFunction (g z) / Real.sqrt 2) ∧
      (∀ r > 0, g (conformalCoordinate r) = r) := by
  have htop : Tendsto (fun r : ℝ =>
      ∫ t in transitionEnd..r, (warpingFunction t / Real.sqrt 2)⁻¹) atTop atTop := by
    exact tendsto_conformalCoordinate_atTop.congr conformalCoordinate_eq_antiderivative
  have hbot : Tendsto (fun r : ℝ =>
      ∫ t in transitionEnd..r, (warpingFunction t / Real.sqrt 2)⁻¹) (𝓝[>] 0) atBot := by
    exact tendsto_conformalCoordinate_atBot.congr conformalCoordinate_eq_antiderivative
  obtain ⟨g, hc, hm, hp, hd, hi⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_strictMono_inverse_antiderivative
      transitionEnd transitionEnd_pos
      (contDiff_warpingFunction.div_const (Real.sqrt 2))
      (fun r hr => div_pos (warpingFunction_pos hr) (Real.sqrt_pos.mpr (by norm_num)))
      htop hbot
  refine ⟨g, hc, hm, hp, ?_, ?_⟩
  · intro z
    exact hd z
  · intro r hr
    have h := hi r hr
    rwa [← conformalCoordinate_eq_antiderivative] at h

private noncomputable def conformalRadiusWitness : ℝ → ℝ :=
  Classical.choose exists_conformalRadius

private theorem conformalRadiusWitness_spec :
    ContDiff ℝ ∞ conformalRadiusWitness ∧ StrictMono conformalRadiusWitness ∧
      (∀ z, 0 < conformalRadiusWitness z) ∧
      (∀ z, deriv conformalRadiusWitness z =
        warpingFunction (conformalRadiusWitness z) / Real.sqrt 2) ∧
      (∀ r > 0, conformalRadiusWitness (conformalCoordinate r) = r) :=
  Classical.choose_spec exists_conformalRadius

def logConformalCoordinate (t : ℝ) : ℝ := conformalCoordinate (Real.exp t)

theorem contDiff_logConformalCoordinate : ContDiff ℝ ∞ logConformalCoordinate := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact (contDiffOn_conformalCoordinate.contDiffAt
    (isOpen_Ioi.mem_nhds (Real.exp_pos t))).comp t Real.contDiff_exp.contDiffAt

theorem strictMono_logConformalCoordinate : StrictMono logConformalCoordinate := by
  intro x y hxy
  exact strictMonoOn_conformalCoordinate (Real.exp_pos x) (Real.exp_pos y) (Real.exp_lt_exp.mpr hxy)

private theorem hasDerivAt_logConformalCoordinate (t : ℝ) :
    HasDerivAt logConformalCoordinate
      (Real.sqrt 2 / warpingFunction (Real.exp t) * Real.exp t) t :=
  (hasDerivAt_conformalCoordinate (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)

private theorem logConformalCoordinate_derivative_pos (t : ℝ) :
    0 < Real.sqrt 2 / warpingFunction (Real.exp t) * Real.exp t :=
  mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num))
    (warpingFunction_pos (Real.exp_pos t))) (Real.exp_pos t)

theorem tendsto_logConformalCoordinate_atTop :
    Tendsto logConformalCoordinate atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop
    (max transitionEnd (b + transitionEnd)))] with t ht
  have hL : transitionEnd ≤ Real.exp t := (le_max_left _ _).trans ht
  change b ≤ conformalCoordinate (Real.exp t)
  rw [conformalCoordinate_cylindrical hL]
  linarith [le_max_right transitionEnd (b + transitionEnd)]

theorem tendsto_logConformalCoordinate_atBot :
    Tendsto logConformalCoordinate atBot atBot := by
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [eventually_le_atBot
    (min (Real.log transitionEnd) (b / Real.sqrt 2 + Real.log transitionEnd))] with t ht
  have htL : t ≤ Real.log transitionEnd := ht.trans (min_le_left _ _)
  have heL : Real.exp t ≤ transitionEnd := by
    simpa only [Real.exp_log transitionEnd_pos] using Real.exp_le_exp.mpr htL
  have hbound := conformalCoordinate_le_log (Real.exp_pos t) heL
  rw [Real.log_exp] at hbound
  apply hbound.trans
  have hb : t - Real.log transitionEnd ≤ b / Real.sqrt 2 := by
    linarith [ht.trans (min_le_right _ _)]
  simpa only [mul_comm] using (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp hb

def logConformalHomeomorph : ℝ ≃ₜ ℝ :=
  (strictMono_logConformalCoordinate.orderIsoOfSurjective logConformalCoordinate
    (contDiff_logConformalCoordinate.continuous.surjective
      tendsto_logConformalCoordinate_atTop tendsto_logConformalCoordinate_atBot)).toHomeomorph

private theorem contDiff_logConformalHomeomorph_symm :
    ContDiff ℝ ∞ (logConformalHomeomorph.symm : ℝ → ℝ) :=
  logConformalHomeomorph.contDiff_symm_deriv
    (fun t => (logConformalCoordinate_derivative_pos t).ne')
    hasDerivAt_logConformalCoordinate contDiff_logConformalCoordinate

def conformalRadius (z : ℝ) : ℝ := Real.exp (logConformalHomeomorph.symm z)

theorem conformalRadius_pos (z : ℝ) : 0 < conformalRadius z := Real.exp_pos _

@[simp] theorem conformalCoordinate_conformalRadius (z : ℝ) :
    conformalCoordinate (conformalRadius z) = z :=
  logConformalHomeomorph.apply_symm_apply z

private theorem conformalRadiusWitness_eq : conformalRadiusWitness = conformalRadius := by
  funext z
  have h := conformalRadiusWitness_spec.2.2.2.2 (conformalRadius z) (conformalRadius_pos z)
  rwa [conformalCoordinate_conformalRadius] at h

theorem contDiff_conformalRadius : ContDiff ℝ ∞ conformalRadius := by
  rw [← conformalRadiusWitness_eq]
  exact conformalRadiusWitness_spec.1

@[simp] theorem conformalRadius_conformalCoordinate {r : ℝ} (hr : 0 < r) :
    conformalRadius (conformalCoordinate r) = r := by
  have h := logConformalHomeomorph.symm_apply_apply (Real.log r)
  have h' : logConformalHomeomorph (Real.log r) = conformalCoordinate r := by
    change conformalCoordinate (Real.exp (Real.log r)) = _
    rw [Real.exp_log hr]
  rw [h'] at h
  rw [conformalRadius, h, Real.exp_log hr]

theorem strictMono_conformalRadius : StrictMono conformalRadius := by
  rw [← conformalRadiusWitness_eq]
  exact conformalRadiusWitness_spec.2.1

@[simp] theorem conformalRadius_zero : conformalRadius 0 = transitionEnd := by
  rw [← conformalCoordinate_transitionEnd, conformalRadius_conformalCoordinate transitionEnd_pos]

theorem conformalRadius_cylindrical {z : ℝ} (hz : 0 ≤ z) :
    conformalRadius z = transitionEnd + z := by
  have hr : 0 < transitionEnd + z := by linarith [transitionEnd_pos]
  have h := conformalRadius_conformalCoordinate hr
  rw [conformalCoordinate_cylindrical (by linarith), add_sub_cancel_left] at h
  exact h

theorem hasDerivAt_conformalRadius (z : ℝ) :
    HasDerivAt conformalRadius (warpingFunction (conformalRadius z) / Real.sqrt 2) z := by
  have hd : deriv conformalRadius z =
      warpingFunction (conformalRadius z) / Real.sqrt 2 := by
    rw [← conformalRadiusWitness_eq]
    exact conformalRadiusWitness_spec.2.2.2.1 z
  simpa only [hd] using
    (contDiff_conformalRadius.differentiable (by simp) z).hasDerivAt

theorem deriv_conformalRadius (z : ℝ) :
    deriv conformalRadius z = warpingFunction (conformalRadius z) / Real.sqrt 2 :=
  (hasDerivAt_conformalRadius z).deriv

end DifferentialGeometry.Geometry.Coordinates
