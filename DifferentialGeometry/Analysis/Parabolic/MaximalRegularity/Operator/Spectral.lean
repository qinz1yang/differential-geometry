import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.L2
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {ι : Type*}

def spectralWeight (lam : ι → ℝ) (σ : ℝ) (i : ι) : ℝ :=
  (1 + lam i) ^ σ

lemma spectralWeight_pos {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (σ : ℝ) (i : ι) :
    0 < spectralWeight lam σ i := by
  unfold spectralWeight
  have h : (1 : ℝ) ≤ 1 + lam i := by linarith [hlam i]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos h) σ

lemma spectralWeight_nonneg {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (σ : ℝ) (i : ι) :
    0 ≤ spectralWeight lam σ i :=
  (spectralWeight_pos hlam σ i).le

@[simp] lemma spectralWeight_zero {lam : ι → ℝ} (i : ι) :
    spectralWeight lam (0 : ℝ) i = 1 := by
  unfold spectralWeight
  exact Real.rpow_zero _

lemma sq_sqrt_spectralWeight {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (σ : ℝ) (i : ι) :
    Real.sqrt (spectralWeight lam σ i) ^ 2 = spectralWeight lam σ i :=
  Real.sq_sqrt (spectralWeight_nonneg hlam σ i)

lemma spectralWeight_add_one {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (i : ι) (σ : ℝ) :
    spectralWeight lam (σ + 1) i =
      spectralWeight lam σ i * (1 + lam i) := by
  have hbase_pos : (0 : ℝ) < 1 + lam i := by linarith [hlam i]
  unfold spectralWeight
  rw [Real.rpow_add hbase_pos, Real.rpow_one]

lemma spectralWeight_add_two {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (i : ι) (σ : ℝ) :
    spectralWeight lam (σ + 2) i =
      spectralWeight lam σ i * (1 + lam i) ^ 2 := by
  have hbase_pos : (0 : ℝ) < 1 + lam i := by linarith [hlam i]
  unfold spectralWeight
  rw [Real.rpow_add hbase_pos,
    show ((2 : ℝ)) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]

def spectralSolMode (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {T : ℝ} (hT : 0 ≤ T) (c : ι → timeL2 ℝ T) (i : ι) :
    timeL2 ℝ T :=
  perModeConvolutionL2 (lam i) (hlam i) hT (c i)

def spectralDerivMode (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {T : ℝ} (hT : 0 ≤ T) (c : ι → timeL2 ℝ T) (i : ι) :
    timeL2 ℝ T :=
  perModeConvolutionDerivL2 (lam i) (hlam i) hT (c i)

theorem norm_spectralSolMode_le (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {T : ℝ} (hT : 0 ≤ T) (c : ι → timeL2 ℝ T) (i : ι) :
    ‖spectralSolMode lam hlam hT c i‖ ≤ T * ‖c i‖ := by
  unfold spectralSolMode
  rw [perModeConvolutionL2_apply]
  exact norm_perModeConvolutionL2Fun_le (lam i) (hlam i) hT _

theorem lambda_mul_norm_spectralSolMode_le (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {T : ℝ} (hT : 0 ≤ T)
    (c : ι → timeL2 ℝ T) (i : ι) :
    lam i * ‖spectralSolMode lam hlam hT c i‖ ≤ ‖c i‖ := by
  have hbase := perModeConvolutionL2_sq_le (lam i) (hlam i) hT (c i)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlam i)] at hbase
  exact hbase

theorem one_add_lambda_mul_norm_spectralSolMode_le (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {T : ℝ} (hT : 0 ≤ T)
    (c : ι → timeL2 ℝ T) (i : ι) :
    (1 + lam i) * ‖spectralSolMode lam hlam hT c i‖ ≤
      (1 + T) * ‖c i‖ := by
  have h1 := norm_spectralSolMode_le lam hlam hT c i
  have h2 := lambda_mul_norm_spectralSolMode_le lam hlam hT c i
  have hexpand : (1 + lam i) * ‖spectralSolMode lam hlam hT c i‖
      = ‖spectralSolMode lam hlam hT c i‖ +
        lam i * ‖spectralSolMode lam hlam hT c i‖ := by ring
  rw [hexpand]
  calc ‖spectralSolMode lam hlam hT c i‖ +
        lam i * ‖spectralSolMode lam hlam hT c i‖
      ≤ T * ‖c i‖ + ‖c i‖ := add_le_add h1 h2
    _ = (1 + T) * ‖c i‖ := by ring

theorem sqrt_lambda_mul_norm_spectralSolMode_le (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {T : ℝ} (hT : 0 ≤ T)
    (c : ι → timeL2 ℝ T) (i : ι) :
    Real.sqrt (lam i) * ‖spectralSolMode lam hlam hT c i‖ ≤
      Real.sqrt T * ‖c i‖ := by
  set phi := ‖spectralSolMode lam hlam hT c i‖ with hphi_def
  set ff := ‖c i‖ with hff_def
  have hphi_nn : 0 ≤ phi := norm_nonneg _
  have hff_nn : 0 ≤ ff := norm_nonneg _
  have h1 : phi ≤ T * ff := norm_spectralSolMode_le lam hlam hT c i
  have h2 : lam i * phi ≤ ff :=
    lambda_mul_norm_spectralSolMode_le lam hlam hT c i
  have hlhs_nn : 0 ≤ Real.sqrt (lam i) * phi :=
    mul_nonneg (Real.sqrt_nonneg _) hphi_nn
  have hrhs_nn : 0 ≤ Real.sqrt T * ff :=
    mul_nonneg (Real.sqrt_nonneg _) hff_nn
  have hsqL : (Real.sqrt (lam i) * phi) ^ 2 = lam i * phi * phi := by
    rw [mul_pow, Real.sq_sqrt (hlam i)]; ring
  have hsqR : (Real.sqrt T * ff) ^ 2 = T * ff * ff := by
    rw [mul_pow, Real.sq_sqrt hT]; ring
  have hsq_le : (Real.sqrt (lam i) * phi) ^ 2 ≤ (Real.sqrt T * ff) ^ 2 := by
    rw [hsqL, hsqR]
    calc lam i * phi * phi ≤ ff * phi := mul_le_mul_of_nonneg_right h2 hphi_nn
      _ ≤ ff * (T * ff) := mul_le_mul_of_nonneg_left h1 hff_nn
      _ = T * ff * ff := by ring
  nlinarith [hsq_le, hlhs_nn, hrhs_nn]

theorem one_add_lambda_sqrt_mul_norm_spectralSolMode_le (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (c : ι → timeL2 ℝ T) (i : ι) :
    (1 + lam i) ^ (1 / 2 : ℝ) * ‖spectralSolMode lam hlam hT.le c i‖ ≤
      2 * Real.sqrt T * ‖c i‖ := by
  have hbase_nn : (0 : ℝ) ≤ 1 + lam i := by linarith [hlam i]
  set phi := ‖spectralSolMode lam hlam hT.le c i‖ with hphi_def
  set ff := ‖c i‖ with hff_def
  have hphi_nn : 0 ≤ phi := norm_nonneg _
  have hff_nn : 0 ≤ ff := norm_nonneg _
  have hsqrt_le : (1 + lam i) ^ (1 / 2 : ℝ) ≤ 1 + Real.sqrt (lam i) := by
    have hrw : (1 + lam i) ^ (1 / 2 : ℝ) = Real.sqrt (1 + lam i) := by
      rw [Real.sqrt_eq_rpow]
    rw [hrw]
    have hsl_nn : 0 ≤ Real.sqrt (lam i) := Real.sqrt_nonneg _
    have hrhs_nn : 0 ≤ 1 + Real.sqrt (lam i) := by linarith
    have hsl_sq : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt (hlam i)
    rw [show (1 + Real.sqrt (lam i)) = Real.sqrt ((1 + Real.sqrt (lam i)) ^ 2) from
      (Real.sqrt_sq hrhs_nn).symm]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [hsl_nn, hsl_sq]
  have hconv : phi ≤ Real.sqrt T * ff := by
    have hTle : T ≤ Real.sqrt T := by
      have hsqrt_ge : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
      have hsqrt_le_one : Real.sqrt T ≤ 1 :=
        Real.sqrt_le_one.mpr hT1
      nlinarith [Real.sqrt_nonneg T, hsqrt_ge, hsqrt_le_one]
    calc phi ≤ T * ff := norm_spectralSolMode_le lam hlam hT.le c i
      _ ≤ Real.sqrt T * ff := mul_le_mul_of_nonneg_right hTle hff_nn
  have hhalf : Real.sqrt (lam i) * phi ≤ Real.sqrt T * ff :=
    sqrt_lambda_mul_norm_spectralSolMode_le lam hlam hT.le c i
  calc (1 + lam i) ^ (1 / 2 : ℝ) * phi
      ≤ (1 + Real.sqrt (lam i)) * phi := mul_le_mul_of_nonneg_right hsqrt_le hphi_nn
    _ = phi + Real.sqrt (lam i) * phi := by ring
    _ ≤ Real.sqrt T * ff + Real.sqrt T * ff := add_le_add hconv hhalf
    _ = 2 * Real.sqrt T * ff := by ring

theorem norm_spectralDerivMode_le (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {T : ℝ} (hT : 0 ≤ T) (c : ι → timeL2 ℝ T) (i : ι) :
    ‖spectralDerivMode lam hlam hT c i‖ ≤ 2 * ‖c i‖ :=
  perModeConvolutionDerivL2_sq_le (lam i) (hlam i) hT (c i)

theorem weighted_spectralSolMode_le (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {a T : ℝ} (hT : 0 ≤ T) (c : ι → timeL2 ℝ T) (i : ι) :
    spectralWeight lam (a + 2) i *
        ‖spectralSolMode lam hlam hT c i‖ ^ 2 ≤
      (1 + T) ^ 2 * (spectralWeight lam a i * ‖c i‖ ^ 2) := by
  have hperMode := one_add_lambda_mul_norm_spectralSolMode_le lam hlam hT c i
  have hwa_nonneg : 0 ≤ spectralWeight lam a i := spectralWeight_nonneg hlam a i
  have hlam_nonneg : 0 ≤ 1 + lam i := by linarith [hlam i]
  have hsol_nonneg : 0 ≤ ‖spectralSolMode lam hlam hT c i‖ := norm_nonneg _
  have hsq : ((1 + lam i) * ‖spectralSolMode lam hlam hT c i‖) ^ 2 ≤
      ((1 + T) * ‖c i‖) ^ 2 := by
    have hrhs_nonneg : 0 ≤ (1 + T) * ‖c i‖ :=
      mul_nonneg (by linarith) (norm_nonneg _)
    have hlhs_nonneg : 0 ≤ (1 + lam i) * ‖spectralSolMode lam hlam hT c i‖ :=
      mul_nonneg hlam_nonneg hsol_nonneg
    nlinarith [hperMode, hlhs_nonneg, hrhs_nonneg]
  calc spectralWeight lam (a + 2) i *
          ‖spectralSolMode lam hlam hT c i‖ ^ 2
      = spectralWeight lam a i *
          (((1 + lam i) * ‖spectralSolMode lam hlam hT c i‖) ^ 2) := by
        rw [spectralWeight_add_two hlam i a]; ring
    _ ≤ spectralWeight lam a i * (((1 + T) * ‖c i‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hwa_nonneg
    _ = (1 + T) ^ 2 * (spectralWeight lam a i * ‖c i‖ ^ 2) := by ring

theorem weighted_spectralSolMode_Ha1_le (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (c : ι → timeL2 ℝ T) (i : ι) :
    spectralWeight lam (a + 1) i *
        ‖spectralSolMode lam hlam hT.le c i‖ ^ 2 ≤
      (2 * Real.sqrt T) ^ 2 * (spectralWeight lam a i * ‖c i‖ ^ 2) := by
  have hperMode := one_add_lambda_sqrt_mul_norm_spectralSolMode_le
    lam hlam hT hT1 c i
  have hwa_nonneg : 0 ≤ spectralWeight lam a i := spectralWeight_nonneg hlam a i
  have hsol_nonneg : 0 ≤ ‖spectralSolMode lam hlam hT.le c i‖ := norm_nonneg _
  have hbase_nn : (0 : ℝ) ≤ 1 + lam i := by linarith [hlam i]
  have hweight_sq : (1 + lam i) = ((1 + lam i) ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast ((1 + lam i) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hbase_nn]
    norm_num
  have hsq : ((1 + lam i) ^ (1 / 2 : ℝ) *
        ‖spectralSolMode lam hlam hT.le c i‖) ^ 2 ≤
      (2 * Real.sqrt T * ‖c i‖) ^ 2 := by
    have hlhs_nonneg : 0 ≤ (1 + lam i) ^ (1 / 2 : ℝ) *
        ‖spectralSolMode lam hlam hT.le c i‖ :=
      mul_nonneg (Real.rpow_nonneg hbase_nn _) hsol_nonneg
    have hrhs_nonneg : 0 ≤ 2 * Real.sqrt T * ‖c i‖ :=
      mul_nonneg (by positivity) (norm_nonneg _)
    nlinarith [hperMode, hlhs_nonneg, hrhs_nonneg]
  calc spectralWeight lam (a + 1) i *
          ‖spectralSolMode lam hlam hT.le c i‖ ^ 2
      = spectralWeight lam a i *
          (((1 + lam i) ^ (1 / 2 : ℝ) *
            ‖spectralSolMode lam hlam hT.le c i‖) ^ 2) := by
        rw [spectralWeight_add_one hlam i a]
        rw [mul_pow]
        rw [← hweight_sq]; ring
    _ ≤ spectralWeight lam a i *
          ((2 * Real.sqrt T * ‖c i‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hwa_nonneg
    _ = (2 * Real.sqrt T) ^ 2 * (spectralWeight lam a i * ‖c i‖ ^ 2) := by ring

theorem weighted_spectralDerivMode_le (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {a T : ℝ} (hT : 0 ≤ T) (c : ι → timeL2 ℝ T) (i : ι) :
    spectralWeight lam a i * ‖spectralDerivMode lam hlam hT c i‖ ^ 2 ≤
      2 ^ 2 * (spectralWeight lam a i * ‖c i‖ ^ 2) := by
  have hbase := norm_spectralDerivMode_le lam hlam hT c i
  have hwa_nonneg : 0 ≤ spectralWeight lam a i := spectralWeight_nonneg hlam a i
  have hsq : ‖spectralDerivMode lam hlam hT c i‖ ^ 2 ≤
      2 ^ 2 * ‖c i‖ ^ 2 := by
    nlinarith [hbase, norm_nonneg (spectralDerivMode lam hlam hT c i),
      norm_nonneg (c i)]
  calc spectralWeight lam a i * ‖spectralDerivMode lam hlam hT c i‖ ^ 2
      ≤ spectralWeight lam a i * (2 ^ 2 * ‖c i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hwa_nonneg
    _ = 2 ^ 2 * (spectralWeight lam a i * ‖c i‖ ^ 2) := by ring

theorem summable_spectralSolMode (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {a T : ℝ} (hT : 0 ≤ T) {c : ι → timeL2 ℝ T}
    (hc : Summable (fun i => spectralWeight lam a i * ‖c i‖ ^ 2)) :
    Summable (fun i => spectralWeight lam (a + 2) i *
      ‖spectralSolMode lam hlam hT c i‖ ^ 2) := by
  have hdom : Summable (fun i => (1 + T) ^ 2 *
      (spectralWeight lam a i * ‖c i‖ ^ 2)) := hc.mul_left _
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hdom
  · exact mul_nonneg (spectralWeight_nonneg hlam (a + 2) i) (sq_nonneg _)
  · exact weighted_spectralSolMode_le lam hlam hT c i

theorem summable_spectralSolMode_Ha1 (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {a T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {c : ι → timeL2 ℝ T}
    (hc : Summable (fun i => spectralWeight lam a i * ‖c i‖ ^ 2)) :
    Summable (fun i => spectralWeight lam (a + 1) i *
      ‖spectralSolMode lam hlam hT.le c i‖ ^ 2) := by
  have hdom : Summable (fun i => (2 * Real.sqrt T) ^ 2 *
      (spectralWeight lam a i * ‖c i‖ ^ 2)) := hc.mul_left _
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hdom
  · exact mul_nonneg (spectralWeight_nonneg hlam (a + 1) i) (sq_nonneg _)
  · exact weighted_spectralSolMode_Ha1_le lam hlam hT hT1 c i

theorem summable_spectralDerivMode (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {a T : ℝ} (hT : 0 ≤ T) {c : ι → timeL2 ℝ T}
    (hc : Summable (fun i => spectralWeight lam a i * ‖c i‖ ^ 2)) :
    Summable (fun i => spectralWeight lam a i *
      ‖spectralDerivMode lam hlam hT c i‖ ^ 2) := by
  have hdom : Summable (fun i => 2 ^ 2 *
      (spectralWeight lam a i * ‖c i‖ ^ 2)) := hc.mul_left _
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hdom
  · exact mul_nonneg (spectralWeight_nonneg hlam a i) (sq_nonneg _)
  · exact weighted_spectralDerivMode_le lam hlam hT c i

structure SpectralModes (lam : ι → ℝ) (σ : ℝ) (T : ℝ) where
  coeff : ι → timeL2 ℝ T
  weighted_summable :
    Summable (fun i => spectralWeight lam σ i * ‖coeff i‖ ^ 2)

namespace SpectralModes

variable {lam : ι → ℝ} {σ : ℝ} {T : ℝ}

noncomputable def norm (c : SpectralModes lam σ T) : ℝ :=
  Real.sqrt (∑' i, spectralWeight lam σ i * ‖c.coeff i‖ ^ 2)

protected lemma norm_nonneg (c : SpectralModes lam σ T) : 0 ≤ c.norm :=
  Real.sqrt_nonneg _

lemma norm_sq (hlam : ∀ i, 0 ≤ lam i) (c : SpectralModes lam σ T) :
    c.norm ^ 2 = ∑' i, spectralWeight lam σ i * ‖c.coeff i‖ ^ 2 := by
  rw [norm, Real.sq_sqrt]
  exact tsum_nonneg (fun i =>
    mul_nonneg (spectralWeight_nonneg hlam σ i) (sq_nonneg _))

@[ext] lemma ext {c d : SpectralModes lam σ T} (h : c.coeff = d.coeff) :
    c = d := by
  cases c; cases d; cases h; rfl

end SpectralModes

def maximalRegularitySolutionFieldOfSpectral (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 ≤ T)
    (c : SpectralModes lam a T) :
    SpectralModes lam (a + 2) T where
  coeff i := spectralSolMode lam hlam hT c.coeff i
  weighted_summable := summable_spectralSolMode lam hlam hT (c := c.coeff) c.weighted_summable

@[simp] lemma maximalRegularitySolutionFieldOfSpectral_coeff
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 ≤ T)
    (c : SpectralModes lam a T) (i : ι) :
    (maximalRegularitySolutionFieldOfSpectral lam hlam hT c).coeff i =
      spectralSolMode lam hlam hT c.coeff i := rfl

def maximalRegularityDerivFieldOfSpectral (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 ≤ T)
    (c : SpectralModes lam a T) :
    SpectralModes lam a T where
  coeff i := spectralDerivMode lam hlam hT c.coeff i
  weighted_summable := summable_spectralDerivMode lam hlam hT (c := c.coeff) c.weighted_summable

@[simp] lemma maximalRegularityDerivFieldOfSpectral_coeff
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 ≤ T)
    (c : SpectralModes lam a T) (i : ι) :
    (maximalRegularityDerivFieldOfSpectral lam hlam hT c).coeff i =
      spectralDerivMode lam hlam hT c.coeff i := rfl

def maximalRegularitySolutionFieldHa1OfSpectral (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (c : SpectralModes lam a T) :
    SpectralModes lam (a + 1) T where
  coeff i := spectralSolMode lam hlam hT.le c.coeff i
  weighted_summable :=
    summable_spectralSolMode_Ha1 lam hlam hT hT1 (c := c.coeff) c.weighted_summable

@[simp] lemma maximalRegularitySolutionFieldHa1OfSpectral_coeff
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (c : SpectralModes lam a T) (i : ι) :
    (maximalRegularitySolutionFieldHa1OfSpectral lam hlam hT hT1 c).coeff i =
      spectralSolMode lam hlam hT.le c.coeff i := rfl

theorem maximalRegularityOp_norm_Ha2_le_of_spectral (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 < T)
    (c : SpectralModes lam a T) :
    (maximalRegularitySolutionFieldOfSpectral lam hlam hT.le c).norm ≤
      (1 + T) * c.norm := by
  have hsum : (∑' i, spectralWeight lam (a + 2) i *
        ‖spectralSolMode lam hlam hT.le c.coeff i‖ ^ 2) ≤
      (1 + T) ^ 2 *
        (∑' i, spectralWeight lam a i * ‖c.coeff i‖ ^ 2) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum
      (fun i => weighted_spectralSolMode_le lam hlam hT.le c.coeff i)
      (summable_spectralSolMode lam hlam hT.le (c := c.coeff) c.weighted_summable)
      (c.weighted_summable.mul_left _)
  have hsq : (maximalRegularitySolutionFieldOfSpectral lam hlam hT.le c).norm ^ 2 ≤
      ((1 + T) * c.norm) ^ 2 := by
    have hout : (maximalRegularitySolutionFieldOfSpectral lam hlam hT.le c).norm ^ 2 =
        ∑' i, spectralWeight lam (a + 2) i *
          ‖spectralSolMode lam hlam hT.le c.coeff i‖ ^ 2 :=
      SpectralModes.norm_sq hlam _
    rw [hout, mul_pow, SpectralModes.norm_sq hlam]
    exact hsum
  have hleft_nn :=
    (maximalRegularitySolutionFieldOfSpectral lam hlam hT.le c).norm_nonneg
  have hright_nn : 0 ≤ (1 + T) * c.norm :=
    mul_nonneg (by linarith) c.norm_nonneg
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hleft_nn, Real.sqrt_sq hright_nn] at h

theorem maximalRegularityOp_norm_deriv_le_of_spectral (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 < T)
    (c : SpectralModes lam a T) :
    (maximalRegularityDerivFieldOfSpectral lam hlam hT.le c).norm ≤
      2 * c.norm := by
  have hsum : (∑' i, spectralWeight lam a i *
        ‖spectralDerivMode lam hlam hT.le c.coeff i‖ ^ 2) ≤
      2 ^ 2 * (∑' i, spectralWeight lam a i * ‖c.coeff i‖ ^ 2) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum
      (fun i => weighted_spectralDerivMode_le lam hlam hT.le c.coeff i)
      (summable_spectralDerivMode lam hlam hT.le (c := c.coeff) c.weighted_summable)
      (c.weighted_summable.mul_left _)
  have hsq : (maximalRegularityDerivFieldOfSpectral lam hlam hT.le c).norm ^ 2 ≤
      (2 * c.norm) ^ 2 := by
    have hout : (maximalRegularityDerivFieldOfSpectral lam hlam hT.le c).norm ^ 2 =
        ∑' i, spectralWeight lam a i *
          ‖spectralDerivMode lam hlam hT.le c.coeff i‖ ^ 2 :=
      SpectralModes.norm_sq hlam _
    rw [hout, mul_pow, SpectralModes.norm_sq hlam]
    exact hsum
  have hleft_nn :=
    (maximalRegularityDerivFieldOfSpectral lam hlam hT.le c).norm_nonneg
  have hright_nn : 0 ≤ 2 * c.norm :=
    mul_nonneg (by norm_num) c.norm_nonneg
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hleft_nn, Real.sqrt_sq hright_nn] at h

theorem maximalRegularitySolFieldHa1_norm_le_of_spectral (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (c : SpectralModes lam a T) :
    (maximalRegularitySolutionFieldHa1OfSpectral lam hlam hT hT1 c).norm ≤
      2 * Real.sqrt T * c.norm := by
  have hsum : (∑' i, spectralWeight lam (a + 1) i *
        ‖spectralSolMode lam hlam hT.le c.coeff i‖ ^ 2) ≤
      (2 * Real.sqrt T) ^ 2 *
        (∑' i, spectralWeight lam a i * ‖c.coeff i‖ ^ 2) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum
      (fun i => weighted_spectralSolMode_Ha1_le lam hlam hT hT1 c.coeff i)
      (summable_spectralSolMode_Ha1 lam hlam hT hT1 (c := c.coeff) c.weighted_summable)
      (c.weighted_summable.mul_left _)
  have hsq : (maximalRegularitySolutionFieldHa1OfSpectral lam hlam hT hT1 c).norm ^ 2 ≤
      (2 * Real.sqrt T * c.norm) ^ 2 := by
    have hout : (maximalRegularitySolutionFieldHa1OfSpectral lam hlam hT hT1 c).norm ^ 2 =
        ∑' i, spectralWeight lam (a + 1) i *
          ‖spectralSolMode lam hlam hT.le c.coeff i‖ ^ 2 :=
      SpectralModes.norm_sq hlam _
    rw [hout, mul_pow, mul_pow, SpectralModes.norm_sq hlam]
    nlinarith [hsum]
  have hleft_nn :=
    (maximalRegularitySolutionFieldHa1OfSpectral lam hlam hT hT1 c).norm_nonneg
  have hright_nn : 0 ≤ 2 * Real.sqrt T * c.norm :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) c.norm_nonneg
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hleft_nn, Real.sqrt_sq hright_nn] at h

structure SpectralH1 (lam : ι → ℝ) (σ : ℝ) (T : ℝ) where
  initial : ι → ℝ
  initial_summable :
    Summable (fun i => spectralWeight lam σ i * (initial i) ^ 2)
  deriv : SpectralModes lam σ T

namespace SpectralH1

variable {lam : ι → ℝ} {σ : ℝ} {T : ℝ}

noncomputable def norm (u : SpectralH1 lam σ T) : ℝ :=
  Real.sqrt ((∑' i, spectralWeight lam σ i * (u.initial i) ^ 2) +
    ∑' i, spectralWeight lam σ i * ‖u.deriv.coeff i‖ ^ 2)

protected lemma norm_nonneg (u : SpectralH1 lam σ T) : 0 ≤ u.norm :=
  Real.sqrt_nonneg _

lemma norm_sq (hlam : ∀ i, 0 ≤ lam i) (u : SpectralH1 lam σ T) :
    u.norm ^ 2 = (∑' i, spectralWeight lam σ i * (u.initial i) ^ 2) +
      ∑' i, spectralWeight lam σ i * ‖u.deriv.coeff i‖ ^ 2 := by
  rw [norm, Real.sq_sqrt]
  exact add_nonneg
    (tsum_nonneg (fun i =>
      mul_nonneg (spectralWeight_nonneg hlam σ i) (sq_nonneg _)))
    (tsum_nonneg (fun i =>
      mul_nonneg (spectralWeight_nonneg hlam σ i) (sq_nonneg _)))

end SpectralH1

def maximalRegularityOpOfSpectral (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 < T)
    (c : SpectralModes lam a T) :
    SpectralH1 lam a T where
  initial := fun _ => 0
  initial_summable := by
    convert (summable_zero : Summable (fun _ : ι => (0 : ℝ))) using 1
    funext i
    simp
  deriv := maximalRegularityDerivFieldOfSpectral lam hlam hT.le c

@[simp] lemma maximalRegularityOpOfSpectral_initial
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 < T)
    (c : SpectralModes lam a T) :
    (maximalRegularityOpOfSpectral lam hlam hT c).initial = fun _ => 0 := rfl

@[simp] lemma maximalRegularityOpOfSpectral_deriv
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 < T)
    (c : SpectralModes lam a T) :
    (maximalRegularityOpOfSpectral lam hlam hT c).deriv =
      maximalRegularityDerivFieldOfSpectral lam hlam hT.le c := rfl

theorem maximalRegularityOp_norm_le_of_spectral (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 < T)
    (c : SpectralModes lam a T) :
    (maximalRegularityOpOfSpectral lam hlam hT c).norm ≤ 2 * c.norm := by
  have hderiv := maximalRegularityOp_norm_deriv_le_of_spectral lam hlam hT c
  have hsq : (maximalRegularityOpOfSpectral lam hlam hT c).norm ^ 2 ≤
      (2 * c.norm) ^ 2 := by
    rw [SpectralH1.norm_sq hlam, maximalRegularityOpOfSpectral_deriv]
    have hzero : (∑' i, spectralWeight lam a i *
        ((maximalRegularityOpOfSpectral lam hlam hT c).initial i) ^ 2) = 0 := by
      simp [maximalRegularityOpOfSpectral_initial]
    rw [hzero, zero_add]
    rw [← SpectralModes.norm_sq hlam
      (maximalRegularityDerivFieldOfSpectral lam hlam hT.le c)]
    have hnn :=
      (maximalRegularityDerivFieldOfSpectral lam hlam hT.le c).norm_nonneg
    nlinarith [hderiv, hnn, c.norm_nonneg]
  have hleft_nn := (maximalRegularityOpOfSpectral lam hlam hT c).norm_nonneg
  have hright_nn : 0 ≤ 2 * c.norm :=
    mul_nonneg (by norm_num) c.norm_nonneg
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hleft_nn, Real.sqrt_sq hright_nn] at h


def spectralLaplacian (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {σ T : ℝ} (c : SpectralModes lam (σ + 2) T) :
    SpectralModes lam σ T where
  coeff i := -(lam i) • c.coeff i
  weighted_summable := by
    have hle : ∀ i, spectralWeight lam σ i *
        ‖-(lam i) • c.coeff i‖ ^ 2 ≤
        spectralWeight lam (σ + 2) i * ‖c.coeff i‖ ^ 2 := by
      intro i
      have hw : spectralWeight lam σ i * (lam i) ^ 2 ≤
          spectralWeight lam (σ + 2) i := by
        rw [spectralWeight_add_two hlam i σ]
        have hwσ : 0 ≤ spectralWeight lam σ i := spectralWeight_nonneg hlam σ i
        nlinarith [sq_nonneg (1 + lam i), sq_nonneg (lam i), hlam i, hwσ]
      calc spectralWeight lam σ i * ‖-(lam i) • c.coeff i‖ ^ 2
          = (spectralWeight lam σ i * (lam i) ^ 2) * ‖c.coeff i‖ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hlam i)]
            ring
        _ ≤ spectralWeight lam (σ + 2) i * ‖c.coeff i‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    refine Summable.of_nonneg_of_le (fun i => ?_) hle c.weighted_summable
    exact mul_nonneg (spectralWeight_nonneg hlam σ i) (sq_nonneg _)

@[simp] lemma spectralLaplacian_coeff (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {σ T : ℝ} (c : SpectralModes lam (σ + 2) T) (i : ι) :
    (spectralLaplacian lam hlam c).coeff i = -(lam i) • c.coeff i := rfl

theorem maximalRegularityOp_solves_of_spectral (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) {a T : ℝ} (hT : 0 ≤ T)
    (c : SpectralModes lam a T) (i : ι) :
    (maximalRegularityDerivFieldOfSpectral lam hlam hT c).coeff i =
      (spectralLaplacian lam hlam
        (maximalRegularitySolutionFieldOfSpectral lam hlam hT c)).coeff i +
        c.coeff i := by
  simp only [maximalRegularityDerivFieldOfSpectral_coeff,
    maximalRegularitySolutionFieldOfSpectral_coeff, spectralLaplacian_coeff,
    spectralDerivMode, spectralSolMode]
  rw [perModeConvolutionDerivL2_apply, sub_eq_neg_add, neg_smul]

def spectralHomogeneousMode (lam : ι → ℝ) {T : ℝ}
    (u : ι → ℝ) (i : ι) : timeL2 ℝ T :=
  TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
    (f := fun t => Real.exp (-(lam i) * t) * u i)
    (Continuous.continuousOn (by fun_prop))

def spectralHomogeneousDerivMode (lam : ι → ℝ) {T : ℝ}
    (u : ι → ℝ) (i : ι) : timeL2 ℝ T :=
  TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
    (f := fun t => -(lam i) *
      (Real.exp (-(lam i) * t) * u i))
    (Continuous.continuousOn (by fun_prop))

theorem spectralHomogeneousDerivMode_eq_smul (lam : ι → ℝ)
    {T : ℝ} (u : ι → ℝ) (i : ι) :
    spectralHomogeneousDerivMode lam (T := T) u i =
      (-(lam i)) • spectralHomogeneousMode lam (T := T) u i := by
  refine Lp.ext ?_
  have hderiv : spectralHomogeneousDerivMode lam (T := T) u i
      =ᵐ[timeMeasure T] fun t => -(lam i) *
        (Real.exp (-(lam i) * t) * u i) :=
    TimeSobolev.coeFn_ofContinuousOn _
  have hmode : spectralHomogeneousMode lam (T := T) u i
      =ᵐ[timeMeasure T] fun t =>
        Real.exp (-(lam i) * t) * u i :=
    TimeSobolev.coeFn_ofContinuousOn _
  have hsmul := Lp.coeFn_smul (-(lam i))
    (spectralHomogeneousMode lam (T := T) u i)
  filter_upwards [hderiv, hmode, hsmul] with t htderiv htmode htsmul
  rw [htderiv, htsmul, Pi.smul_apply, htmode, smul_eq_mul]

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry

end
