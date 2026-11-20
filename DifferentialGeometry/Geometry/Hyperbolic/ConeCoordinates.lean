module

public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import DifferentialGeometry.Analysis.Complex.NormSq
public import DifferentialGeometry.Geometry.Hyperbolic.UpperHalfPlane

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem coneHeight_gt {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) (hzv : z ≠ v) :
    v.im < coneHeight v z := by
  have hr1 := norm_coneDisc_lt_one hv hz
  have hr0 : 0 < ‖coneDisc v z‖ := norm_pos_iff.2 (coneDisc_ne_zero hv hz hzv)
  rw [coneHeight, lt_div_iff₀ (by linarith)]
  nlinarith

theorem discInv_im_pos {a w : ℂ} (ha : 0 < a.im) (hw : ‖w‖ < 1) : 0 < (discInv a w).im := by
  rw [UpperHalfPlane.cayleyTransformInv_im a hw]
  have h1 : normSq w < 1 := by
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]
  have h2 : 0 < normSq (1 - w) := normSq_pos.2 (one_sub_ne_zero_of_norm_lt_one hw)
  apply div_pos _ h2
  nlinarith

theorem discInv_coneDisc {a ζ : ℂ} (ha : 0 < a.im) (hζ : 0 < ζ.im) :
    discInv a (coneDisc a ζ) = ζ := by
  have e := mul_one_sub_coneDisc ha hζ
  have h1 : 1 - coneDisc a ζ ≠ 0 := one_sub_ne_zero_of_norm_lt_one (norm_coneDisc_lt_one ha hζ)
  rw [discInv, ← e, mul_div_cancel_right₀ _ h1]

theorem hasDerivAt_discInv (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (discInv a) ((a - conj a) / (1 - w) ^ 2) w := by
  have h1 := one_sub_ne_zero_of_norm_lt_one hw
  have hn : HasDerivAt (fun x : ℂ => a - conj a * x) (0 - conj a * 1) w :=
    (hasDerivAt_const w a).sub ((hasDerivAt_id' w).const_mul (conj a))
  have hd : HasDerivAt (fun x : ℂ => 1 - x) (0 - 1) w :=
    (hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id' w)
  have h := hn.div hd h1
  unfold discInv
  convert h using 1
  field_simp
  ring

theorem wall_quadratic_discInv (A B C : ℝ) (a : ℂ) {w : ℂ} (hw : w ≠ 1) :
    (A * normSq (discInv a w) + B * (discInv a w).re + C) * normSq (1 - w) =
      (A * normSq a + B * a.re + C) * (1 + normSq w) -
        2 * (conj w * (A * a ^ 2 + B * a + C)).re := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  have hn : normSq (1 - w) ≠ 0 := normSq_eq_zero.not.2 h1
  rw [discInv, normSq_div, div_re]
  field_simp
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im,
    add_re, add_im, ofReal_re, ofReal_im]
  ring

theorem quadratic_interp_nonneg {s₀ m R t : ℝ} (hs : 0 < s₀) (hm0 : 0 ≤ m) (hm : m < 1)
    (h1 : 0 ≤ s₀ * (1 + m) - 2 * R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ s₀ * (1 + t ^ 2 * m) - 2 * (t * R) := by
  have e : s₀ * (1 + t ^ 2 * m) - 2 * (t * R) =
      t * (s₀ * (1 + m) - 2 * R) + (1 - t) * s₀ * (1 - m * t) := by ring
  rw [e]
  have : 0 ≤ (1 - t) * s₀ * (1 - m * t) := by
    apply mul_nonneg (mul_nonneg (by linarith) hs.le)
    nlinarith
  nlinarith [mul_nonneg ht0 h1]

theorem wall_quadratic_discInv_nonneg {A B C : ℝ} {a w : ℂ}
    (hpos : 0 < A * normSq a + B * a.re + C) (hw : ‖w‖ < 1)
    (h : 0 ≤ A * normSq (discInv a w) + B * (discInv a w).re + C) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    0 ≤ A * normSq (discInv a ((t : ℂ) * w)) + B * (discInv a ((t : ℂ) * w)).re + C := by
  have hw1 : w ≠ 1 := fun h' => by rw [h'] at hw; simp at hw
  have htw : ‖(t : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    nlinarith [norm_nonneg w]
  have htw1 : (t : ℂ) * w ≠ 1 := fun h' => by rw [h'] at htw; simp at htw
  have e1 := wall_quadratic_discInv A B C a hw1
  have e2 := wall_quadratic_discInv A B C a htw1
  have hn1 : 0 < normSq (1 - w) := normSq_pos.2 (sub_ne_zero.2 (Ne.symm hw1))
  have hn2 : 0 < normSq (1 - (t : ℂ) * w) := normSq_pos.2 (sub_ne_zero.2 (Ne.symm htw1))
  have hm : normSq w < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]
  have key : 0 ≤ (A * normSq (discInv a ((t : ℂ) * w)) + B * (discInv a ((t : ℂ) * w)).re + C) *
      normSq (1 - (t : ℂ) * w) := by
    rw [e2]
    have hconj : conj ((t : ℂ) * w) = (t : ℂ) * conj w := by simp
    have hnorm : normSq ((t : ℂ) * w) = t ^ 2 * normSq w := by
      rw [normSq_mul, normSq_ofReal]; ring
    rw [hconj, hnorm, mul_assoc, re_ofReal_mul]
    have h1' : 0 ≤ (A * normSq a + B * a.re + C) * (1 + normSq w) -
        2 * (conj w * (A * a ^ 2 + B * a + C)).re := by
      rw [← e1]; exact mul_nonneg h hn1.le
    exact quadratic_interp_nonneg hpos (normSq_nonneg w) hm h1' ht0 ht1
  exact nonneg_of_mul_nonneg_left key hn2

private theorem norm_coneDisc_eq_sqrt (v z : ℂ) :
    ‖coneDisc v z‖ = Real.sqrt (normSq (z - v) / normSq (z - conj v)) := by
  rw [← normSq_coneDisc, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]

private theorem hasDerivAt_normSq_curve {γ : ℝ → ℂ} {V : ℂ} (hγ : HasDerivAt γ V 0) (c : ℂ) :
    HasDerivAt (fun t => normSq (γ t - c))
      (2 * ((γ 0 - c).re * V.re + (γ 0 - c).im * V.im)) 0 := by
  simpa only using HasDerivAt.normSq (hγ.sub_const c)

theorem hasDerivAt_coneHeight_curve {v : ℂ} {γ : ℝ → ℂ} {V : ℂ} (hv : 0 < v.im)
    (hγ : HasDerivAt γ V 0) (hz : 0 < (γ 0).im) (hzv : γ 0 ≠ v) :
    HasDerivAt (fun t => coneHeight v (γ t))
      (v.im / ((1 - ‖coneDisc v (γ 0)‖) ^ 2 * ‖coneDisc v (γ 0)‖) *
        ((2 * ((γ 0 - v).re * V.re + (γ 0 - v).im * V.im) * normSq (γ 0 - conj v) -
          normSq (γ 0 - v) * (2 * ((γ 0 - conj v).re * V.re + (γ 0 - conj v).im * V.im))) /
            normSq (γ 0 - conj v) ^ 2)) 0 := by
  have hN := normSq_sub_conj_pos hv hz
  have hr1 := norm_coneDisc_lt_one hv hz
  have hr0 : 0 < ‖coneDisc v (γ 0)‖ := norm_pos_iff.2 (coneDisc_ne_zero hv hz hzv)
  have hq := (hasDerivAt_normSq_curve hγ v).div (hasDerivAt_normSq_curve hγ (conj v)) hN.ne'
  have hq0 : normSq (γ 0 - v) / normSq (γ 0 - conj v) ≠ 0 := by
    have : 0 < normSq (γ 0 - v) := normSq_pos.2 (sub_ne_zero.2 hzv)
    positivity
  have hs := hq.sqrt hq0
  have e : (fun t => ‖coneDisc v (γ t)‖) =
      fun t => Real.sqrt (normSq (γ t - v) / normSq (γ t - conj v)) :=
    funext fun t => norm_coneDisc_eq_sqrt v (γ t)
  have hsq : Real.sqrt (normSq (γ 0 - v) / normSq (γ 0 - conj v)) = ‖coneDisc v (γ 0)‖ :=
    (norm_coneDisc_eq_sqrt v (γ 0)).symm
  have hs' : HasDerivAt (fun t => ‖coneDisc v (γ t)‖)
      ((2 * ((γ 0 - v).re * V.re + (γ 0 - v).im * V.im) * normSq (γ 0 - conj v) -
          normSq (γ 0 - v) * (2 * ((γ 0 - conj v).re * V.re + (γ 0 - conj v).im * V.im))) /
            normSq (γ 0 - conj v) ^ 2 / (2 * ‖coneDisc v (γ 0)‖)) 0 := by
    rw [e, ← hsq]
    exact hs
  have hne : (fun t => 1 - ‖coneDisc v (γ t)‖) 0 ≠ 0 := by
    dsimp only
    linarith
  have h := ((hs'.const_add 1).const_mul v.im).div (hs'.const_sub 1) hne
  refine h.congr_deriv ?_
  have h1 : 1 - ‖coneDisc v (γ 0)‖ ≠ 0 := by linarith
  field_simp
  ring

theorem coneDisc_injOn {v z z' : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) (hz' : 0 < z'.im)
    (h : coneDisc v z = coneDisc v z') : z = z' := by
  have e := mul_one_sub_coneDisc hv hz
  have e' := mul_one_sub_coneDisc hv hz'
  rw [h] at e
  have h1 : 1 - coneDisc v z' ≠ 0 := one_sub_ne_zero_of_norm_lt_one (norm_coneDisc_lt_one hv hz')
  exact mul_right_cancel₀ h1 (e.trans e'.symm)

end DifferentialGeometry.Geometry.Hyperbolic
