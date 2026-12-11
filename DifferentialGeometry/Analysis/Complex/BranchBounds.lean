module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Basic.Complex.Basic
public import DifferentialGeometry.Analysis.Calculus.BilinearBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private theorem eventually_norm_fderiv_power_mul_le
    {b : ℂ → ℂ} {a : ℂ} (hb : ContDiffAt ℝ 1 b a) (hb0 : b a = 0)
    (m : ℕ) :
    ∃ C > 0, ∀ᶠ z in 𝓝 a,
      DifferentiableAt ℝ (fun w => (w - a) ^ m * b w) z ∧
      ‖fderiv ℝ (fun w => (w - a) ^ m * b w) z‖ ≤ C * ‖z - a‖ ^ m := by
  have hbd : ∀ᶠ z in 𝓝 a, DifferentiableAt ℝ b z :=
    (hb.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
  obtain ⟨C₀, hC₀, hbound⟩ :=
    Asymptotics.isBigO_iff'.mp (hb.differentiableAt (by norm_num)).isBigO_sub
  have hbval : ∀ᶠ z in 𝓝 a, ‖b z‖ ≤ C₀ * ‖z - a‖ := by
    simpa only [hb0, sub_zero] using hbound
  induction m with
  | zero =>
      refine ⟨‖fderiv ℝ b a‖ + 1, by positivity, ?_⟩
      have hbD : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ b z‖ < ‖fderiv ℝ b a‖ + 1 :=
        (hb.continuousAt_fderiv one_ne_zero).norm.eventually
          (gt_mem_nhds (by linarith))
      filter_upwards [hbd, hbD] with z hzd hzD
      simpa only [pow_zero, one_mul, mul_one] using And.intro hzd hzD.le
  | succ m ih =>
      obtain ⟨C, hC, hCm⟩ := ih
      let T := ContinuousLinearMap.mul ℝ ℂ
      refine ⟨‖T‖ * (C + C₀) + 1, by positivity, ?_⟩
      filter_upwards [hCm, hbval] with z hz hzb
      have hzid : DifferentiableAt ℝ (fun w : ℂ => w - a) z :=
        differentiableAt_id.sub_const a
      have hzidD : ‖fderiv ℝ (fun w : ℂ => w - a) z‖ ≤ 1 := by
        have hsub : HasFDerivAt (fun w : ℂ => w - a)
            (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_sub_const (𝕜 := ℝ) a
        rw [hsub.fderiv]
        exact ContinuousLinearMap.norm_id_le
      have heq : (fun w : ℂ => (w - a) ^ (m + 1) * b w) =
          (fun w => T (w - a) ((w - a) ^ m * b w)) := by
        funext w
        change (w - a) ^ (m + 1) * b w = (w - a) * ((w - a) ^ m * b w)
        rw [pow_succ]
        ring
      rw [heq]
      refine ⟨hzid.mul hz.1, ?_⟩
      have hval : ‖(z - a) ^ m * b z‖ ≤ C₀ * ‖z - a‖ ^ (m + 1) := by
        calc
          _ = ‖z - a‖ ^ m * ‖b z‖ := by rw [norm_mul, norm_pow]
          _ ≤ ‖z - a‖ ^ m * (C₀ * ‖z - a‖) :=
            mul_le_mul_of_nonneg_left hzb (pow_nonneg (norm_nonneg _) _)
          _ = _ := by rw [pow_succ]; ring
      calc
        _ ≤ ‖T‖ * (‖z - a‖ * ‖fderiv ℝ (fun w => (w - a) ^ m * b w) z‖ +
            ‖fderiv ℝ (fun w : ℂ => w - a) z‖ * ‖(z - a) ^ m * b z‖) :=
          ContinuousLinearMap.norm_fderiv_bilinear_le
            (E := ℂ) (F := ℂ) (G := ℂ) (X := ℂ) T
            (f := fun w : ℂ => w - a) (g := fun w : ℂ => (w - a) ^ m * b w)
            (x := z) hzid hz.1
        _ ≤ ‖T‖ * (‖z - a‖ * (C * ‖z - a‖ ^ m) +
            1 * (C₀ * ‖z - a‖ ^ (m + 1))) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add
              (mul_le_mul_of_nonneg_left hz.2 (norm_nonneg _))
              (mul_le_mul hzidD hval (norm_nonneg _) zero_le_one))
            (norm_nonneg _)
        _ ≤ (‖T‖ * (C + C₀) + 1) * ‖z - a‖ ^ (m + 1) := by
          rw [pow_succ]
          nlinarith [pow_nonneg (norm_nonneg (z - a)) m,
            mul_nonneg (norm_nonneg (z - a)) (pow_nonneg (norm_nonneg (z - a)) m)]

private def realDifferentialOfComplex : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (2 : ℝ) •
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℝ Complex.reCLM).comp Complex.reCLM -
      (ContinuousLinearMap.smulRightL ℝ ℂ ℝ Complex.imCLM).comp Complex.imCLM)

private theorem realDifferentialOfComplex_reconstruct (L : ℂ →L[ℝ] ℝ) :
    realDifferentialOfComplex (⟨L 1 / 2, -L Complex.I / 2⟩ : ℂ) = L := by
  ext v
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have hLv : L v = v.re * L 1 + v.im * L Complex.I := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hLv]
  simp [realDifferentialOfComplex, smul_eq_mul]
  ring

theorem norm_fderiv_fderiv_le_of_wirtinger_factor
    {h : ℂ → ℝ} {B : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hB : ContDiffAt ℝ 1 B a) (hB0 : B a = 0)
    (hfac : ∀ᶠ z in 𝓝 a,
      (⟨fderiv ℝ h z 1 / 2, -fderiv ℝ h z Complex.I / 2⟩ : ℂ) =
        (z - a) ^ m * B z) :
    ∃ C > 0, ∀ᶠ z in 𝓝 a,
      DifferentiableAt ℝ (fderiv ℝ h) z ∧
      ‖fderiv ℝ (fderiv ℝ h) z‖ ≤ C * ‖z - a‖ ^ m := by
  obtain ⟨C, hC, hbound⟩ := eventually_norm_fderiv_power_mul_le hB hB0 m
  let R := realDifferentialOfComplex
  have heq : fderiv ℝ h =ᶠ[𝓝 a] fun z => R ((z - a) ^ m * B z) := by
    filter_upwards [hfac] with z hz
    rw [← hz]
    exact (realDifferentialOfComplex_reconstruct _).symm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp heq
  refine ⟨‖R‖ * C + 1, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds a hr, hbound] with z hz hzb
  have hnear : fderiv ℝ h =ᶠ[𝓝 z] fun w => R ((w - a) ^ m * B w) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => hball hw
  have hd := R.hasFDerivAt.comp z hzb.1.hasFDerivAt
  have hh := hd.congr_of_eventuallyEq hnear
  refine ⟨hh.differentiableAt, ?_⟩
  rw [hh.fderiv]
  calc
    _ ≤ ‖R‖ * ‖fderiv ℝ (fun w => (w - a) ^ m * B w) z‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R‖ * (C * ‖z - a‖ ^ m) :=
      mul_le_mul_of_nonneg_left hzb.2 (norm_nonneg _)
    _ ≤ (‖R‖ * C + 1) * ‖z - a‖ ^ m := by
      nlinarith [pow_nonneg (norm_nonneg (z - a)) m]

end DifferentialGeometry.Analysis
