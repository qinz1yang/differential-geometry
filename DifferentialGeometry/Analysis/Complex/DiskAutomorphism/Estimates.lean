module

public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Complex

theorem normSq_one_sub_ge {a z : ℂ} {t : ℝ} (ha : ‖a‖ ≤ t) (ht : t < 1) (hz : ‖z‖ < 1) :
    (1 - t) ^ 2 ≤ normSq (1 - a * z) := by
  rw [normSq_eq_norm_sq]
  have h1 : 1 - t ≤ ‖1 - a * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (a * z)
    rw [norm_one, norm_mul] at this
    have : ‖a‖ * ‖z‖ ≤ t := by
      calc
        ‖a‖ * ‖z‖ ≤ t * 1 :=
          mul_le_mul ha hz.le (norm_nonneg _) ((norm_nonneg a).trans ha)
        _ = t := mul_one t
    linarith
  exact pow_le_pow_left₀ (by linarith) h1 2

theorem norm_sub_le_two_mul_diskMoebius {v z : ℂ} (hv : ‖v‖ < 1) (hz : ‖z‖ < 1) :
    ‖z - v‖ ≤ 2 * ‖diskMoebius v z‖ := by
  have hd := diskMoebius_denominator_ne_zero hv hz.le
  have e : z - v = diskMoebius v z * (1 - conj v * z) := by
    rw [diskMoebius, div_mul_cancel₀ _ hd]
  have hb : ‖1 - conj v * z‖ ≤ 2 := by
    calc
      ‖1 - conj v * z‖ ≤ ‖(1 : ℂ)‖ + ‖conj v * z‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_mul, Complex.norm_conj]
        have hm : ‖v‖ * ‖z‖ ≤ 1 := by
          calc
            ‖v‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hv.le (norm_nonneg z)
            _ ≤ 1 := by simpa only [one_mul] using hz.le
        linarith only [hm]
  rw [e, norm_mul]
  calc
    ‖diskMoebius v z‖ * ‖1 - conj v * z‖ ≤ ‖diskMoebius v z‖ * 2 :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = 2 * ‖diskMoebius v z‖ := mul_comm _ _

private theorem normSq_diskMoebius_eq (p W : ℂ) :
    normSq (diskMoebius p W) = normSq (W - p) / normSq (1 - conj p * W) := by
  rw [diskMoebius, map_div₀]

private theorem normSq_sub_circle (p W : ℂ) (t : ℝ) :
    normSq (W * exp ((t : ℂ) * I) - p) =
      normSq W - 2 * (conj p * (W * exp ((t : ℂ) * I))).re + normSq p := by
  have hn : normSq (exp ((t : ℂ) * I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, _root_.Complex.norm_exp_ofReal_mul_I]
    norm_num
  have e : normSq (W * exp ((t : ℂ) * I) - p) =
      normSq (W * exp ((t : ℂ) * I)) - 2 * (conj p * (W * exp ((t : ℂ) * I))).re + normSq p := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
    ring
  rw [e, map_mul, hn, mul_one]

private theorem normSq_one_sub_circle (p W : ℂ) (t : ℝ) :
    normSq (1 - conj p * (W * exp ((t : ℂ) * I))) =
      1 - 2 * (conj p * (W * exp ((t : ℂ) * I))).re + normSq p * normSq W := by
  have hn : normSq (exp ((t : ℂ) * I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, _root_.Complex.norm_exp_ofReal_mul_I]
    norm_num
  have e : normSq (1 - conj p * (W * exp ((t : ℂ) * I))) =
      1 - 2 * (conj p * (W * exp ((t : ℂ) * I))).re +
        normSq (conj p * (W * exp ((t : ℂ) * I))) := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
    ring
  rw [e, map_mul, map_mul, hn, mul_one, Complex.normSq_conj]

private theorem hasDerivAt_re_conj_mul_circle (p W : ℂ) :
    HasDerivAt (fun t : ℝ => (conj p * (W * exp ((t : ℂ) * I))).re)
      (-(conj p * W).im) 0 := by
  have h : HasDerivAt (fun t : ℝ => conj p * (W * exp ((t : ℂ) * I))) (conj p * W * I) 0 := by
    have he : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * I)) I 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp
      simpa using this
    have := (he.const_mul W).const_mul (conj p)
    simpa [mul_assoc] using this
  have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h)
  refine hre.congr_deriv ?_
  simp [mul_re, I_re, I_im]

private theorem hasDerivAt_normSq_diskMoebius_circle {p W : ℂ} (h : 1 - conj p * W ≠ 0) :
    HasDerivAt (fun t : ℝ => normSq (diskMoebius p (W * exp ((t : ℂ) * I))))
      (2 * (conj p * W).im * (1 - normSq p) * (1 - normSq W) /
        normSq (1 - conj p * W) ^ 2) 0 := by
  have hq : (fun t : ℝ => normSq (diskMoebius p (W * exp ((t : ℂ) * I)))) = fun t : ℝ =>
      (normSq W - 2 * (conj p * (W * exp ((t : ℂ) * I))).re + normSq p) /
        (1 - 2 * (conj p * (W * exp ((t : ℂ) * I))).re + normSq p * normSq W) := by
    funext t
    rw [normSq_diskMoebius_eq, normSq_sub_circle, normSq_one_sub_circle]
  rw [hq]
  have hr := hasDerivAt_re_conj_mul_circle p W
  have hN := ((hr.const_mul 2).const_sub (normSq W)).add_const (normSq p)
  have hD := ((hr.const_mul 2).const_sub 1).add_const (normSq p * normSq W)
  have hD0 : 1 - 2 * (conj p * (W * exp (((0 : ℝ) : ℂ) * I))).re + normSq p * normSq W ≠ 0 := by
    rw [← normSq_one_sub_circle]
    simpa using normSq_eq_zero.not.2 h
  have hdiv := hN.div hD hD0
  refine hdiv.congr_deriv ?_
  have e1 : 1 - 2 * (conj p * (W * exp (((0 : ℝ) : ℂ) * I))).re + normSq p * normSq W =
      normSq (1 - conj p * W) := by
    rw [← normSq_one_sub_circle]
    simp
  have e2 : normSq W - 2 * (conj p * (W * exp (((0 : ℝ) : ℂ) * I))).re + normSq p =
      normSq (W - p) := by
    rw [← normSq_sub_circle]
    simp
  rw [e1, e2]
  have hp : normSq (1 - conj p * W) ≠ 0 := normSq_eq_zero.not.2 h
  rw [div_eq_div_iff (pow_ne_zero 2 hp) (pow_ne_zero 2 hp)]
  have := Complex.normSq_diskMoebius_identity p W
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re,
    one_im] at this ⊢
  linear_combination (-(2 * (p.re * W.im - p.im * W.re)) *
    ((1 - (p.re * W.re + p.im * W.im)) ^ 2 + (-(p.re * W.im - p.im * W.re)) ^ 2)) * this

theorem hasDerivAt_norm_diskMoebius_circle {q m : ℂ} (h : 1 - conj q * m ≠ 0)
    (hne : diskMoebius q m ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖diskMoebius q (m * exp ((t : ℂ) * I))‖)
      ((conj q * m).im * (1 - normSq q) * (1 - normSq m) /
        (normSq (1 - conj q * m) ^ 2 * ‖diskMoebius q m‖)) 0 := by
  have hn := hasDerivAt_normSq_diskMoebius_circle h
  have h0 : normSq (diskMoebius q (m * exp (((0 : ℝ) : ℂ) * I))) ≠ 0 := by
    simpa using normSq_eq_zero.not.2 hne
  have hs := hn.sqrt h0
  have e : (fun t : ℝ => ‖diskMoebius q (m * exp ((t : ℂ) * I))‖) =
      fun t : ℝ => Real.sqrt (normSq (diskMoebius q (m * exp ((t : ℂ) * I)))) := by
    funext t
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  refine hs.congr_deriv ?_
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [Complex.normSq_eq_norm_sq (diskMoebius q m), Real.sqrt_sq (norm_nonneg _)]
  have hm : ‖diskMoebius q m‖ ≠ 0 := norm_ne_zero_iff.2 hne
  have hN : normSq (1 - conj q * m) ≠ 0 := normSq_eq_zero.not.2 h
  field_simp

end Complex
