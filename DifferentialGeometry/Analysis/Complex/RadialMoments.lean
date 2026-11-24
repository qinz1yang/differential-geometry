module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.TaylorSeries
public import DifferentialGeometry.Analysis.Integration.PolarDisk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate NNReal

namespace DifferentialGeometry.Analysis

private theorem hasDerivAt_sin_div_frequency {m : ℕ} (hm : 0 < m) (s : ℝ) :
    HasDerivAt (fun r : ℝ => Real.sin (2 * Real.pi * m * r) / (2 * Real.pi * m))
      (Real.cos (2 * Real.pi * m * s)) s := by
  have hfreq : 2 * Real.pi * (m : ℝ) ≠ 0 := by positivity
  simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hfreq] using
    (((hasDerivAt_id s).const_mul (2 * Real.pi * m)).sin).div_const (2 * Real.pi * m)

private theorem hasDerivAt_neg_cos_div_frequency {m : ℕ} (hm : 0 < m) (s : ℝ) :
    HasDerivAt (fun r : ℝ => -Real.cos (2 * Real.pi * m * r) / (2 * Real.pi * m))
      (Real.sin (2 * Real.pi * m * s)) s := by
  have hfreq : 2 * Real.pi * (m : ℝ) ≠ 0 := by positivity
  simpa only [id_eq, Pi.neg_apply, mul_one, neg_mul, neg_neg, mul_div_cancel_right₀ _ hfreq] using
    ((((hasDerivAt_id s).const_mul (2 * Real.pi * m)).cos).neg).div_const
      (2 * Real.pi * m)

private theorem periodic_sin_div_frequency (m : ℕ) :
    Function.Periodic
      (fun s : ℝ => Real.sin (2 * Real.pi * m * s) / (2 * Real.pi * m)) 1 := by
  intro s
  dsimp only
  rw [show 2 * Real.pi * (m : ℝ) * (s + 1) =
    2 * Real.pi * m * s + m * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi]

private theorem periodic_neg_cos_div_frequency (m : ℕ) :
    Function.Periodic
      (fun s : ℝ => -Real.cos (2 * Real.pi * m * s) / (2 * Real.pi * m)) 1 := by
  intro s
  dsimp only
  rw [show 2 * Real.pi * (m : ℝ) * (s + 1) =
    2 * Real.pi * m * s + m * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]

private theorem lipschitzWith_sin_div_frequency {m : ℕ} (hm : 0 < m) :
    LipschitzWith 1
      (fun s : ℝ => Real.sin (2 * Real.pi * m * s) / (2 * Real.pi * m)) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun s => (hasDerivAt_sin_div_frequency hm s).differentiableAt)
  intro s
  rw [(hasDerivAt_sin_div_frequency hm s).deriv]
  exact_mod_cast Real.abs_cos_le_one (2 * Real.pi * m * s)

private theorem lipschitzWith_neg_cos_div_frequency {m : ℕ} (hm : 0 < m) :
    LipschitzWith 1
      (fun s : ℝ => -Real.cos (2 * Real.pi * m * s) / (2 * Real.pi * m)) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun s => (hasDerivAt_neg_cos_div_frequency hm s).differentiableAt)
  intro s
  rw [(hasDerivAt_neg_cos_div_frequency hm s).deriv]
  exact_mod_cast Real.abs_sin_le_one (2 * Real.pi * m * s)

private theorem conj_exp_mul_I_pow (θ : ℝ) (m : ℕ) :
    conj (Complex.exp ((θ : ℂ) * Complex.I)) ^ m =
      (Real.cos ((m : ℝ) * θ) : ℂ) - (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
  rw [← map_pow, ← Complex.exp_nat_mul]
  have he : (m : ℂ) * ((θ : ℂ) * Complex.I) = ((m * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem integral_fourier_eq_zero_of_periodic_variations
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (θ : P → ℝ) (hθ : AEMeasurable θ μ) {F : P → ℝ} (hF : Integrable F μ)
    (hvariation : ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ →
      (∃ C : ℝ≥0, LipschitzWith C ψ) → Function.Periodic ψ 1 →
      (∫ p, deriv ψ (θ p / (2 * Real.pi)) * F p ∂μ) = 0)
    {m : ℕ} (hm : 0 < m) :
    (∫ p, (F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m ∂μ) = 0 := by
  have hcos := hvariation
    (fun s : ℝ => Real.sin (2 * Real.pi * m * s) / (2 * Real.pi * m))
    (fun s => (hasDerivAt_sin_div_frequency hm s).differentiableAt)
    ⟨1, lipschitzWith_sin_div_frequency hm⟩ (periodic_sin_div_frequency m)
  have hsin := hvariation
    (fun s : ℝ => -Real.cos (2 * Real.pi * m * s) / (2 * Real.pi * m))
    (fun s => (hasDerivAt_neg_cos_div_frequency hm s).differentiableAt)
    ⟨1, lipschitzWith_neg_cos_div_frequency hm⟩ (periodic_neg_cos_div_frequency m)
  have harg (r : ℝ) : 2 * Real.pi * (m : ℝ) * (r / (2 * Real.pi)) = m * r := by
    field_simp
  simp only [(hasDerivAt_sin_div_frequency hm _).deriv, harg] at hcos
  simp only [(hasDerivAt_neg_cos_div_frequency hm _).deriv, harg] at hsin
  have hem : AEStronglyMeasurable
      (fun p => conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m) μ := by
    have he := (Complex.continuous_exp.measurable.comp_aemeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable hθ).mul_const Complex.I)).aestronglyMeasurable
    exact (Complex.continuous_conj.comp_aestronglyMeasurable he).pow m
  have he_bound : ∀ᵐ p ∂μ, ‖conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m‖ ≤ (1 : ℝ) := by
    filter_upwards with p
    simp only [norm_pow, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, one_pow, le_refl]
  have hi := hF.ofReal.mul_bdd hem he_bound
  apply Complex.ext
  · change (∫ p, (F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m ∂μ).re = 0
    have hre := integral_re hi
    change (∫ p, ((F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m).re ∂μ) =
      (∫ p, (F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m ∂μ).re at hre
    rw [← hre]
    calc
      _ = ∫ p, Real.cos (m * θ p) * F p ∂μ := by
        apply integral_congr_ae
        filter_upwards with p
        rw [conj_exp_mul_I_pow]
        simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          mul_one, sub_zero]
        ring
      _ = 0 := hcos
  · change (∫ p, (F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m ∂μ).im = 0
    have him := integral_im hi
    change (∫ p, ((F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m).im ∂μ) =
      (∫ p, (F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m ∂μ).im at him
    rw [← him]
    calc
      _ = ∫ p, -(Real.sin (m * θ p) * F p) ∂μ := by
        apply integral_congr_ae
        filter_upwards with p
        rw [conj_exp_mul_I_pow]
        simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          mul_one, zero_sub]
        ring
      _ = 0 := by rw [integral_neg, hsin, neg_zero]

private theorem integrable_radial_real_part
    {h : ℂ → ℂ} (hh : IntegrableOn h (Metric.ball 0 1)) :
    IntegrableOn (fun z => (h z * Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2).re)
      (Metric.ball 0 1) := by
  have hem : AEStronglyMeasurable
      (fun z : ℂ => Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2)
        (volume.restrict (Metric.ball 0 1)) :=
    ((Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp Complex.measurable_arg).mul_const Complex.I)).pow_const 2).aestronglyMeasurable
  have he_bound : ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball 0 1)),
      ‖Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2‖ ≤ (1 : ℝ) := by
    filter_upwards with z
    simp only [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, le_refl]
  exact (hh.mul_bdd hem he_bound).re

theorem integrable_radial_fourier_moment
    {h : ℂ → ℂ} (hh : IntegrableOn h (Metric.ball 0 1)) (m : ℕ) :
    IntegrableOn (fun z =>
      ((h z * Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2).re : ℂ) *
        conj (Complex.exp ((z.arg : ℂ) * Complex.I)) ^ m) (Metric.ball 0 1) := by
  have he : AEStronglyMeasurable
      (fun z : ℂ => Complex.exp ((z.arg : ℂ) * Complex.I))
        (volume.restrict (Metric.ball 0 1)) :=
    (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp Complex.measurable_arg).mul_const Complex.I)).aestronglyMeasurable
  have hem := (Complex.continuous_conj.comp_aestronglyMeasurable he).pow m
  have he_bound : ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball 0 1)),
      ‖conj (Complex.exp ((z.arg : ℂ) * Complex.I)) ^ m‖ ≤ (1 : ℝ) := by
    filter_upwards with z
    simp only [norm_pow, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, one_pow, le_refl]
  exact (integrable_radial_real_part hh).ofReal.mul_bdd hem he_bound

theorem integral_radial_fourier_eq_zero_of_periodic_variations
    {h : ℂ → ℂ} (hh : IntegrableOn h (Metric.ball 0 1))
    (hvariation : ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ →
      (∃ C : ℝ≥0, LipschitzWith C ψ) → Function.Periodic ψ 1 →
      (∫ z in Metric.ball 0 1, deriv ψ (z.arg / (2 * Real.pi)) *
        (h z * Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2).re) = 0)
    (n : ℕ) :
    (∫ z in Metric.ball 0 1,
      ((h z * Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2).re : ℂ) *
        conj (Complex.exp ((z.arg : ℂ) * Complex.I)) ^ (n + 2)) = 0 := by
  exact integral_fourier_eq_zero_of_periodic_variations Complex.arg
    Complex.measurable_arg.aemeasurable (integrable_radial_real_part hh) hvariation (by positivity)

end DifferentialGeometry.Analysis

end
end

section

namespace DifferentialGeometry.Analysis.Complex

theorem integral_circleMap_mul_pow_eq_zero {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (k : ℕ) :
    (∫ θ in 0..2 * Real.pi, h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (k + 1)) = 0 := by
  have hg : DiffContOnCl ℂ (fun z : ℂ => z ^ k * h z) (Metric.ball 0 r) := by
    simpa only [smul_eq_mul, Pi.pow_apply, id_eq] using (differentiable_id.pow k).diffContOnCl.smul hf
  have hz := hg.circleIntegral_eq_zero hr.le
  have hfactor : (∮ z in C(0, r), z ^ k * h z) =
      ((r : ℂ) ^ (k + 1) * Complex.I) *
        ∫ θ in 0..2 * Real.pi, h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (k + 1) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    simp only [deriv_circleMap, smul_eq_mul]
    have hcircle : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by
      simp [circleMap_zero]
    simp only [hcircle, mul_pow, pow_succ]
    ring
  rw [hfactor] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')) Complex.I_ne_zero)

end DifferentialGeometry.Analysis.Complex

end

section

open MeasureTheory Set
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis.Complex

theorem integral_circleMap_mul_conj_pow {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in 0..2 * Real.pi, h (circleMap 0 r θ) * conj (circleMap 0 1 θ) ^ n) =
      (2 * (Real.pi : ℂ) * (r : ℂ) ^ n / (n.factorial : ℂ)) * iteratedDeriv n h 0 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hkernel (θ : ℝ) :
      deriv (circleMap 0 r) θ *
          ((1 / circleMap 0 r θ ^ (n + 1)) * h (circleMap 0 r θ)) =
        (Complex.I / (r : ℂ) ^ n) *
          (h (circleMap 0 r θ) * conj (circleMap 0 1 θ) ^ n) := by
    have he : circleMap 0 1 θ ≠ 0 := circleMap_ne_center (by norm_num : (1 : ℝ) ≠ 0)
    have hconj : conj (circleMap 0 1 θ) = (circleMap 0 1 θ)⁻¹ :=
      (Complex.inv_eq_conj (by simp)).symm
    have hcircle : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by
      simp [circleMap_zero]
    rw [deriv_circleMap, hconj, hcircle]
    simp only [mul_pow, pow_succ, inv_pow]
    field_simp [hrC, he]
  have hcauchy := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hr n hf
  simp only [circleIntegral, sub_zero, smul_eq_mul] at hcauchy
  simp_rw [hkernel] at hcauchy
  rw [intervalIntegral.integral_const_mul] at hcauchy
  apply mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero (pow_ne_zero n hrC))
  calc
    _ = (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) *
        iteratedDeriv n h 0 := hcauchy
    _ = _ := by field_simp [hrC, hfac]

end DifferentialGeometry.Analysis.Complex

end

section

open MeasureTheory Set
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis.Complex

theorem integral_re_circleMap_mul_sq_mul_conj_pow
    {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in 0..2 * Real.pi,
      (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
        conj (circleMap 0 1 θ) ^ (n + 2)) =
      ((Real.pi : ℂ) * (r : ℂ) ^ n / (n.factorial : ℂ)) * iteratedDeriv n h 0 := by
  have hcont : Continuous (fun θ => h (circleMap 0 r θ)) :=
    hf.continuousOn_ball.comp_continuous (continuous_circleMap 0 r)
      (fun θ => circleMap_mem_closedBall 0 hr.le θ)
  have hneg : IntervalIntegrable (fun θ =>
      h (circleMap 0 r θ) * conj (circleMap 0 1 θ) ^ n) volume 0 (2 * Real.pi) :=
    (hcont.mul ((Complex.continuous_conj.comp (continuous_circleMap 0 1)).pow n)).intervalIntegrable _ _
  have hpos : IntervalIntegrable (fun θ =>
      conj (h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (n + 4)))
      volume 0 (2 * Real.pi) :=
    (Complex.continuous_conj.comp (hcont.mul ((continuous_circleMap 0 1).pow (n + 4)))).intervalIntegrable _ _
  have hsplit (θ : ℝ) :
      (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
          conj (circleMap 0 1 θ) ^ (n + 2) =
        (h (circleMap 0 r θ) * conj (circleMap 0 1 θ) ^ n +
          conj (h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (n + 4))) / 2 := by
    have he : circleMap 0 1 θ ≠ 0 := circleMap_ne_center (by norm_num : (1 : ℝ) ≠ 0)
    have hconj : conj (circleMap 0 1 θ) = (circleMap 0 1 θ)⁻¹ :=
      (Complex.inv_eq_conj (by simp)).symm
    rw [Complex.re_eq_add_conj]
    simp only [map_mul, map_pow, hconj, pow_add, inv_pow]
    field_simp [he]
  have hzero : (∫ θ in 0..2 * Real.pi,
      conj (h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (n + 4))) = 0 := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_conj,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hz := integral_circleMap_mul_pow_eq_zero hr
      hf (n + 3)
    simpa only [Nat.add_assoc, Nat.reduceAdd, map_zero] using congrArg conj hz
  simp_rw [hsplit]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hneg hpos,
    integral_circleMap_mul_conj_pow hr hf n, hzero]
  ring

theorem setIntegral_re_circleMap_mul_sq_mul_conj_pow
    {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
        conj (circleMap 0 1 θ) ^ (n + 2)) =
      ((Real.pi : ℂ) * (r : ℂ) ^ n / (n.factorial : ℂ)) * iteratedDeriv n h 0 := by
  let f : ℝ → ℂ := fun θ =>
    (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
      conj (circleMap 0 1 θ) ^ (n + 2)
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro θ
    dsimp only [f]
    rw [periodic_circleMap 0 r θ, periodic_circleMap 0 1 θ]
  have hshift := hp.intervalIntegral_add_eq (-Real.pi) 0
  simp only [zero_add] at hshift
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hend, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at hshift
  exact hshift.trans (integral_re_circleMap_mul_sq_mul_conj_pow hr hf n)

theorem setIntegral_re_circleMap_exp_arg_sq_mul_conj_pow
    {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      (((h (circleMap 0 r θ) *
        Complex.exp ((Complex.arg (circleMap 0 r θ) : ℂ) * Complex.I) ^ 2).re : ℝ) : ℂ) *
        conj (Complex.exp ((Complex.arg (circleMap 0 r θ) : ℂ) * Complex.I)) ^ (n + 2)) =
      (((Real.pi : ℂ) / (n.factorial : ℂ)) * iteratedDeriv n h 0) * (r : ℂ) ^ n := by
  calc
    _ = ∫ θ in Ioo (-Real.pi) Real.pi,
        (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
          conj (circleMap 0 1 θ) ^ (n + 2) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      have harg : Complex.arg (circleMap 0 r θ) = θ := by
        rw [circleMap_zero, Complex.exp_mul_I]
        exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ.1, hθ.2.le⟩
      dsimp only
      rw [harg]
      simp [circleMap_zero]
    _ = _ := by
      rw [setIntegral_re_circleMap_mul_sq_mul_conj_pow hr hf n]
      ring

end DifferentialGeometry.Analysis.Complex

end

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate NNReal

namespace DifferentialGeometry.Analysis.Complex

theorem integral_re_holomorphic_radial_moment
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hi : IntegrableOn h (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    (∫ z in Metric.ball (0 : ℂ) 1,
      (((h z * Complex.exp ((Complex.arg z : ℂ) * Complex.I) ^ 2).re : ℝ) : ℂ) *
        conj (Complex.exp ((Complex.arg z : ℂ) * Complex.I)) ^ (n + 2)) =
      (((Real.pi : ℂ) / (n.factorial : ℂ)) * iteratedDeriv n h 0) / ((n : ℂ) + 2) := by
  apply integral_unit_disk_eq_of_complex_circle_integral
    (integrable_radial_fourier_moment hi (n + 2)) n
  intro r hr
  exact setIntegral_re_circleMap_exp_arg_sq_mul_conj_pow hr.1
    ((hh.mono (Metric.closedBall_subset_ball hr.2)).diffContOnCl_ball subset_rfl) n

theorem eq_zero_on_unit_disk_of_holomorphic_radial_variations
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hi : IntegrableOn h (Metric.ball (0 : ℂ) 1))
    (hvariation : ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ →
      (∃ C : ℝ≥0, LipschitzWith C ψ) → Function.Periodic ψ 1 →
      (∫ z in Metric.ball (0 : ℂ) 1, deriv ψ (Complex.arg z / (2 * Real.pi)) *
        (h z * Complex.exp ((Complex.arg z : ℂ) * Complex.I) ^ 2).re) = 0) :
    EqOn h 0 (Metric.ball (0 : ℂ) 1) := by
  have hderiv (n : ℕ) : iteratedDeriv n h 0 = 0 := by
    have hmoment := integral_radial_fourier_eq_zero_of_periodic_variations hi hvariation n
    rw [integral_re_holomorphic_radial_moment hh hi n] at hmoment
    have hden : (n : ℂ) + 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hmoment).resolve_right hden)).resolve_left
      (div_ne_zero hpi hfac)
  intro z hz
  have ht := Complex.taylorSeries_eq_on_ball' hz hh
  simp only [hderiv, mul_zero, zero_mul, tsum_zero] at ht
  exact ht.symm

end DifferentialGeometry.Analysis.Complex

end
