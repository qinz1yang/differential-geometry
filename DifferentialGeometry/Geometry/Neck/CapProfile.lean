module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import DifferentialGeometry.Analysis.Calculus.Cutoff.SmoothRamp
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity

@[expose] public section

open Set
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped ContDiff

namespace DifferentialGeometry.RicciFlow.StandardCap

noncomputable def transitionEnd : ℝ := standardCapShift + 1

noncomputable def angle (r : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * ∫ t in (0 : ℝ)..r, Real.smoothTransition (transitionEnd - t)

noncomputable def warpingFunction (r : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (angle r)

theorem transitionStart_pos : 0 < standardCapShift := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  unfold standardCapShift
  rw [sub_pos, lt_div_iff₀ hs]
  linarith [Real.two_le_pi]

theorem transitionStart_lt_transitionEnd : standardCapShift < transitionEnd := by
  simp [transitionEnd]

theorem transitionEnd_pos : 0 < transitionEnd :=
  transitionStart_pos.trans transitionStart_lt_transitionEnd

private theorem transitionEnd_sub_transitionStart : transitionEnd - standardCapShift = 1 := by
  simp [transitionEnd]

private theorem angle_eq_ramp :
    angle = DifferentialGeometry.Analysis.smoothTransitionRamp standardCapShift transitionEnd
      (1 / Real.sqrt 2) := by
  funext r
  simp [angle, DifferentialGeometry.Analysis.smoothTransitionRamp,
    transitionEnd_sub_transitionStart]

private theorem continuous_transition :
    Continuous (fun t : ℝ => Real.smoothTransition (transitionEnd - t)) :=
  Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)

theorem hasDerivAt_angle (r : ℝ) :
    HasDerivAt angle ((1 / Real.sqrt 2) * Real.smoothTransition (transitionEnd - r)) r := by
  rw [angle_eq_ramp]
  simpa [transitionEnd_sub_transitionStart] using
    (DifferentialGeometry.Analysis.hasDerivAt_smoothTransitionRamp
      (a := standardCapShift) (b := transitionEnd) (c := 1 / Real.sqrt 2)
      transitionStart_lt_transitionEnd (r := r))

theorem deriv_angle (r : ℝ) :
    deriv angle r = (1 / Real.sqrt 2) * Real.smoothTransition (transitionEnd - r) :=
  (hasDerivAt_angle r).deriv

theorem contDiff_angle : ContDiff ℝ ∞ angle := by
  rw [angle_eq_ramp]
  exact DifferentialGeometry.Analysis.contDiff_smoothTransitionRamp
    transitionStart_lt_transitionEnd

theorem angle_eq_div_sqrt_two {r : ℝ} (hr : r ≤ standardCapShift) :
    angle r = r / Real.sqrt 2 := by
  rw [angle_eq_ramp,
    DifferentialGeometry.Analysis.smoothTransitionRamp_of_le_left transitionStart_pos
      transitionStart_lt_transitionEnd (c := 1 / Real.sqrt 2) hr]
  ring

@[simp] theorem angle_zero : angle 0 = 0 := by simp [angle]

private theorem angle_right_value :
    (1 / Real.sqrt 2) * (standardCapShift + transitionEnd) / 2 = Real.pi / 2 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hts : standardCapShift = Real.pi / Real.sqrt 2 - 1 / 2 := rfl
  have hte : transitionEnd = Real.pi / Real.sqrt 2 + 1 / 2 := by
    rw [show transitionEnd = standardCapShift + 1 from rfl, hts]
    ring
  have hsum : standardCapShift + transitionEnd = 2 * Real.pi / Real.sqrt 2 := by
    rw [hts, hte]
    field_simp
    ring
  rw [hsum]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

theorem angle_transitionEnd : angle transitionEnd = Real.pi / 2 := by
  rw [angle_eq_ramp,
    DifferentialGeometry.Analysis.smoothTransitionRamp_of_right_le transitionStart_pos
      transitionStart_lt_transitionEnd (c := 1 / Real.sqrt 2) le_rfl]
  exact angle_right_value

theorem angle_eq_pi_div_two {r : ℝ} (hr : transitionEnd ≤ r) :
    angle r = Real.pi / 2 := by
  rw [angle_eq_ramp,
    DifferentialGeometry.Analysis.smoothTransitionRamp_of_right_le transitionStart_pos
      transitionStart_lt_transitionEnd (c := 1 / Real.sqrt 2) hr]
  exact angle_right_value

theorem deriv_angle_nonneg (r : ℝ) : 0 ≤ deriv angle r := by
  rw [deriv_angle]
  exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)

theorem deriv_angle_le (r : ℝ) : deriv angle r ≤ 1 / Real.sqrt 2 := by
  rw [angle_eq_ramp]
  exact DifferentialGeometry.Analysis.deriv_smoothTransitionRamp_le
    transitionStart_lt_transitionEnd (by positivity) r

theorem monotone_angle : Monotone angle :=
  monotone_of_deriv_nonneg (fun r => (hasDerivAt_angle r).differentiableAt) deriv_angle_nonneg

theorem antitone_deriv_angle : Antitone (deriv angle) := by
  rw [angle_eq_ramp]
  exact DifferentialGeometry.Analysis.antitone_deriv_smoothTransitionRamp
    transitionStart_lt_transitionEnd (by positivity)

theorem deriv_deriv_angle_nonpos (r : ℝ) : deriv (deriv angle) r ≤ 0 := by
  rw [angle_eq_ramp]
  exact DifferentialGeometry.Analysis.deriv_deriv_smoothTransitionRamp_nonpos
    transitionStart_lt_transitionEnd (by positivity) r

theorem angle_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ angle r := by
  simpa using monotone_angle hr

theorem angle_le_pi_div_two (r : ℝ) : angle r ≤ Real.pi / 2 := by
  rcases le_total r transitionEnd with hr | hr
  · simpa only [angle_transitionEnd] using monotone_angle hr
  · exact (angle_eq_pi_div_two hr).le

theorem angle_pos {r : ℝ} (hr : 0 < r) : 0 < angle r := by
  rcases le_total r standardCapShift with h | h
  · rw [angle_eq_div_sqrt_two h]
    positivity
  · have ha : 0 < angle standardCapShift := by
      rw [angle_eq_div_sqrt_two le_rfl]
      exact div_pos transitionStart_pos (by positivity)
    exact ha.trans_le (monotone_angle h)

theorem angle_le_div_sqrt_two {r : ℝ} (hr : 0 ≤ r) :
    angle r ≤ r / Real.sqrt 2 := by
  have h := intervalIntegral.integral_mono_on hr
    (continuous_transition.intervalIntegrable (μ := MeasureTheory.volume) 0 r)
    (intervalIntegrable_const (c := (1 : ℝ)))
    (fun t _ => Real.smoothTransition.le_one (transitionEnd - t))
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  unfold angle
  calc
    _ ≤ (1 / Real.sqrt 2) * r := mul_le_mul_of_nonneg_left h (by positivity)
    _ = r / Real.sqrt 2 := by ring

theorem contDiff_warpingFunction : ContDiff ℝ ∞ warpingFunction :=
  contDiff_const.mul contDiff_angle.sin

@[simp] theorem warpingFunction_zero : warpingFunction 0 = 0 := by
  simp [warpingFunction]

theorem warpingFunction_eq_sqrt_two_mul_sin {r : ℝ} (hr : r ≤ standardCapShift) :
    warpingFunction r = Real.sqrt 2 * Real.sin (r / Real.sqrt 2) := by
  rw [warpingFunction, angle_eq_div_sqrt_two hr]

theorem warpingFunction_eq_sqrt_two {r : ℝ} (hr : transitionEnd ≤ r) :
    warpingFunction r = Real.sqrt 2 := by
  rw [warpingFunction, angle_eq_pi_div_two hr, Real.sin_pi_div_two, mul_one]

theorem warpingFunction_pos {r : ℝ} (hr : 0 < r) : 0 < warpingFunction r := by
  apply mul_pos (by positivity)
  exact Real.sin_pos_of_pos_of_lt_pi (angle_pos hr)
    ((angle_le_pi_div_two r).trans_lt (half_lt_self Real.pi_pos))

theorem warpingFunction_le_sqrt_two (r : ℝ) : warpingFunction r ≤ Real.sqrt 2 := by
  exact mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)

theorem warpingFunction_le {r : ℝ} (hr : 0 ≤ r) : warpingFunction r ≤ r := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  calc
    _ ≤ Real.sqrt 2 * angle r :=
      mul_le_mul_of_nonneg_left (Real.sin_le (angle_nonneg hr)) (by positivity)
    _ ≤ Real.sqrt 2 * (r / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left (angle_le_div_sqrt_two hr) (by positivity)
    _ = r := by field_simp

theorem hasDerivAt_warpingFunction (r : ℝ) :
    HasDerivAt warpingFunction
      (Real.sqrt 2 * Real.cos (angle r) * deriv angle r) r := by
  have ha := (contDiff_angle.differentiable (by simp) r).hasDerivAt
  change HasDerivAt (fun y => Real.sqrt 2 * Real.sin (angle y))
    (Real.sqrt 2 * Real.cos (angle r) * deriv angle r) r
  simpa only [mul_assoc] using ha.sin.const_mul (Real.sqrt 2)

theorem deriv_warpingFunction (r : ℝ) :
    deriv warpingFunction r = Real.sqrt 2 * Real.cos (angle r) * deriv angle r :=
  (hasDerivAt_warpingFunction r).deriv

theorem deriv_deriv_warpingFunction (r : ℝ) :
    deriv (deriv warpingFunction) r = Real.sqrt 2 *
      (Real.cos (angle r) * deriv (deriv angle) r -
        Real.sin (angle r) * (deriv angle r) ^ 2) := by
  have ha := (contDiff_angle.differentiable (by simp) r).hasDerivAt
  have had := ((contDiff_infty_iff_deriv.mp contDiff_angle).2.differentiable (by simp) r).hasDerivAt
  have h := ((ha.cos.const_mul (Real.sqrt 2)).mul had).deriv
  have heq : deriv warpingFunction = fun r =>
      Real.sqrt 2 * Real.cos (angle r) * deriv angle r := funext deriv_warpingFunction
  rw [heq]
  change deriv ((fun y => Real.sqrt 2 * Real.cos (angle y)) * deriv angle) r = _
  rw [h]
  ring

theorem deriv_warpingFunction_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ deriv warpingFunction r := by
  rw [deriv_warpingFunction]
  exact mul_nonneg (mul_nonneg (by positivity)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [angle_nonneg hr, Real.pi_pos],
      angle_le_pi_div_two r⟩)) (deriv_angle_nonneg r)

theorem deriv_warpingFunction_le_one (r : ℝ) : deriv warpingFunction r ≤ 1 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [deriv_warpingFunction]
  calc
    _ ≤ Real.sqrt 2 * 1 * deriv angle r :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity))
        (deriv_angle_nonneg r)
    _ ≤ Real.sqrt 2 * 1 * (1 / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left (deriv_angle_le r) (by positivity)
    _ = 1 := by field_simp

theorem deriv_deriv_warpingFunction_nonpos {r : ℝ} (hr : 0 ≤ r) :
    deriv (deriv warpingFunction) r ≤ 0 := by
  rw [deriv_deriv_warpingFunction]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply sub_nonpos.mpr
  calc
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [angle_nonneg hr, Real.pi_pos],
        angle_le_pi_div_two r⟩) (deriv_deriv_angle_nonpos r)
    _ ≤ _ := mul_nonneg
      (Real.sin_nonneg_of_mem_Icc ⟨angle_nonneg hr,
        (angle_le_pi_div_two r).trans (half_le_self Real.pi_pos.le)⟩) (sq_nonneg _)

end DifferentialGeometry.RicciFlow.StandardCap
