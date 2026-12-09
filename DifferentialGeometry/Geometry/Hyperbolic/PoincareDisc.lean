module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ContDiffOn

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate Topology Manifold

namespace DifferentialGeometry.Geometry.Hyperbolic

def coneDisc (v z : ℂ) : ℂ := (z - v) / (z - conj v)

theorem sub_conj_ne_zero {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) : z - conj v ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem normSq_sub_conj_pos {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    0 < normSq (z - conj v) :=
  normSq_pos.2 (sub_conj_ne_zero hv hz)

theorem normSq_sub_conj_eq (v z : ℂ) :
    normSq (z - conj v) = normSq (z - v) + 4 * z.im * v.im := by
  simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
  ring

theorem normSq_coneDisc (v z : ℂ) :
    normSq (coneDisc v z) = normSq (z - v) / normSq (z - conj v) := by
  rw [coneDisc, map_div₀]

theorem norm_coneDisc_eq_sqrt (v z : ℂ) :
    ‖coneDisc v z‖ = Real.sqrt (normSq (z - v) / normSq (z - conj v)) := by
  rw [← normSq_coneDisc, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]

theorem one_sub_normSq_coneDisc {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    1 - normSq (coneDisc v z) = 4 * z.im * v.im / normSq (z - conj v) := by
  have hp := normSq_sub_conj_pos hv hz
  rw [normSq_coneDisc v z, normSq_sub_conj_eq v z] at *
  field_simp
  ring

theorem normSq_coneDisc_lt_one {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    normSq (coneDisc v z) < 1 := by
  have h := one_sub_normSq_coneDisc hv hz
  have hp := normSq_sub_conj_pos hv hz
  have : 0 < 4 * z.im * v.im / normSq (z - conj v) := by positivity
  linarith

theorem norm_coneDisc_lt_one {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    ‖coneDisc v z‖ < 1 := by
  have h := normSq_coneDisc_lt_one hv hz
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg (coneDisc v z)]

theorem coneDisc_ne_zero {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) (hzv : z ≠ v) :
    coneDisc v z ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 hzv) (sub_conj_ne_zero hv hz)

theorem one_sub_coneDisc {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    1 - coneDisc v z = (v - conj v) / (z - conj v) := by
  have h := sub_conj_ne_zero hv hz
  rw [coneDisc]
  field_simp
  ring

theorem normSq_one_sub_coneDisc {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    normSq (1 - coneDisc v z) = 4 * v.im ^ 2 / normSq (z - conj v) := by
  rw [one_sub_coneDisc hv hz, map_div₀]
  congr 1
  simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
  ring

theorem im_eq_coneDisc {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    z.im = v.im * (1 - normSq (coneDisc v z)) / normSq (1 - coneDisc v z) := by
  have hp := normSq_sub_conj_pos hv hz
  rw [one_sub_normSq_coneDisc hv hz, normSq_one_sub_coneDisc hv hz]
  field_simp

theorem mul_one_sub_coneDisc {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    z * (1 - coneDisc v z) = v - conj v * coneDisc v z := by
  have h := sub_conj_ne_zero hv hz
  rw [coneDisc]
  field_simp
  ring

theorem coneDisc_self (v : ℂ) : coneDisc v v = 0 := by
  simp [coneDisc]

theorem coneDisc_vertical (v z : ℂ) :
    coneDisc v (2 * (v.re : ℂ) - conj z) = conj (coneDisc v z) := by
  have h1 : 2 * (v.re : ℂ) - conj z - v = conj (v - z) := by
    apply Complex.ext <;> simp <;> ring
  have h2 : 2 * (v.re : ℂ) - conj z - conj v = conj (conj v - z) := by
    apply Complex.ext <;> simp <;> ring
  rw [coneDisc, coneDisc, h1, h2, ← map_div₀]
  congr 1
  rw [← neg_sub z v, ← neg_sub z (conj v), neg_div_neg_eq]

theorem im_coneDisc_mul (v z : ℂ) :
    (coneDisc v z).im * normSq (z - conj v) = 2 * v.im * (v.re - z.re) := by
  by_cases h : z - conj v = 0
  · have h1 : z.re = v.re := by simpa using congrArg Complex.re (sub_eq_zero.1 h)
    rw [h, map_zero, mul_zero, h1, sub_self, mul_zero]
  · have hp : normSq (z - conj v) ≠ 0 := normSq_eq_zero.not.2 h
    rw [coneDisc, div_im]
    field_simp
    simp only [sub_re, sub_im, conj_re, conj_im]
    ring

theorem coneDisc_mul_normSq (v z : ℂ) :
    coneDisc v z * (normSq (z - conj v) : ℂ) = (z - v) * conj (z - conj v) := by
  by_cases h : z - conj v = 0
  · simp [coneDisc, h]
  · rw [coneDisc, Complex.normSq_eq_conj_mul_self]
    field_simp

theorem re_coneDisc_mul_normSq (v z : ℂ) :
    (coneDisc v z).re * normSq (z - conj v) = (z.re - v.re) ^ 2 + z.im ^ 2 - v.im ^ 2 := by
  have h := congrArg Complex.re (coneDisc_mul_normSq v z)
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, sub_im, conj_re,
    conj_im] at h
  rw [h]
  ring

theorem coneDisc_circle_aux {c r : ℝ} (hr : r ≠ 0) {u z : ℂ} (huu : u * conj u = r ^ 2)
    (hz : conj z - c ≠ 0) :
    coneDisc ((c : ℂ) + u) ((c : ℂ) + (r : ℂ) ^ 2 / (conj z - c)) =
      u / conj u * conj (coneDisc ((c : ℂ) + u) z) := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at huu
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hr) huu.symm
  have hub : conj u ≠ 0 := (map_ne_zero _).2 hu
  simp only [coneDisc, map_div₀, map_sub, map_add, Complex.conj_ofReal, Complex.conj_conj]
  rw [← huu]
  set ζ := conj z - (c : ℂ) with hζdef
  have e1 : (c : ℂ) + u * conj u / ζ - ((c : ℂ) + u) = u * (conj u - ζ) / ζ := by
    field_simp
    ring
  have e2 : (c : ℂ) + u * conj u / ζ - ((c : ℂ) + conj u) = conj u * (u - ζ) / ζ := by
    field_simp
    ring
  have e3 : conj z - ((c : ℂ) + conj u) = ζ - conj u := by
    rw [hζdef]
    ring
  have e4 : conj z - ((c : ℂ) + u) = ζ - u := by
    rw [hζdef]
    ring
  rw [e1, e2, e3, e4]
  by_cases h : ζ - u = 0
  · have h' : u - ζ = 0 := by rw [← neg_sub, h, neg_zero]
    simp [h, h']
  · have h' : u - ζ ≠ 0 := by
      intro h''
      apply h
      rw [← neg_sub, h'', neg_zero]
    field_simp
    ring

theorem coneDisc_circle {c r ψ : ℝ} (hr : r ≠ 0) {z : ℂ} (hz : z ≠ c) :
    coneDisc ((c : ℂ) + (r : ℂ) * exp (ψ * I)) ((c : ℂ) + (r : ℂ) ^ 2 / (conj z - c)) =
      exp (2 * ψ * I) * conj (coneDisc ((c : ℂ) + (r : ℂ) * exp (ψ * I)) z) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have hub : conj ((r : ℂ) * exp (ψ * I)) = (r : ℂ) * exp (-(ψ * I)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have huu : (r : ℂ) * exp (ψ * I) * conj ((r : ℂ) * exp (ψ * I)) = (r : ℂ) ^ 2 := by
    rw [hub, mul_mul_mul_comm, ← Complex.exp_add]
    simp [sq]
  have hζ : conj z - c ≠ 0 := by
    intro h
    apply hz
    have : conj z = c := sub_eq_zero.1 h
    rw [← Complex.conj_conj z, this, Complex.conj_ofReal]
  rw [coneDisc_circle_aux hr huu hζ, hub, mul_div_mul_left _ _ hrc]
  congr 1
  rw [div_eq_iff (Complex.exp_ne_zero _), ← Complex.exp_add]
  congr 1
  ring

theorem im_rot_coneDisc_mul (c r ψ : ℝ) (z : ℂ) :
    (exp (-(ψ * I)) * coneDisc ((c : ℂ) + (r : ℂ) * exp (ψ * I)) z).im *
        normSq (z - conj ((c : ℂ) + (r : ℂ) * exp (ψ * I))) =
      -Real.sin ψ * ((z.re - c) ^ 2 + z.im ^ 2 - r ^ 2) := by
  have h := coneDisc_mul_normSq ((c : ℂ) + (r : ℂ) * exp (ψ * I)) z
  have h2 : (exp (-(ψ * I)) * coneDisc ((c : ℂ) + (r : ℂ) * exp (ψ * I)) z).im *
      normSq (z - conj ((c : ℂ) + (r : ℂ) * exp (ψ * I))) =
      (exp (-(ψ * I)) * (coneDisc ((c : ℂ) + (r : ℂ) * exp (ψ * I)) z *
        (normSq (z - conj ((c : ℂ) + (r : ℂ) * exp (ψ * I))) : ℂ))).im := by
    rw [← mul_assoc, Complex.mul_im (cexp _ * _) _, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h2, h]
  have hn : exp (-(ψ * I)) = (Real.cos ψ : ℂ) - (Real.sin ψ : ℂ) * I := by
    rw [show -(ψ * I) = ((-ψ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hp : exp ((ψ : ℂ) * I) = (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I := by
    rw [Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hn, hp]
  simp only [map_sub, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  have hs := Real.sin_sq_add_cos_sq ψ
  linear_combination (r ^ 2 * Real.sin ψ) * hs

theorem coneDisc_sub_coneDisc {v w z : ℂ} (hv : 0 < v.im) (hw : 0 < w.im) (hz : 0 < z.im) :
    coneDisc v z - coneDisc v w =
      -(coneDisc w z * ((conj w - v) / (w - conj v)) *
        (1 - conj (coneDisc v w) * coneDisc v z)) := by
  have h1 := sub_conj_ne_zero hv hz
  have h2 := sub_conj_ne_zero hv hw
  have h3 : conj w - v ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have h4 := sub_conj_ne_zero hw hz
  simp only [coneDisc, map_div₀, map_sub, Complex.conj_conj]
  field_simp
  ring

theorem norm_conj_sub_div {v w : ℂ} (hv : 0 < v.im) (hw : 0 < w.im) :
    ‖(conj w - v) / (w - conj v)‖ = 1 := by
  have h2 := sub_conj_ne_zero hv hw
  have : conj w - v = conj (w - conj v) := by simp
  rw [this, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 h2)]

theorem norm_coneDisc_moebius {v w z : ℂ} (hv : 0 < v.im) (hw : 0 < w.im) (hz : 0 < z.im) :
    ‖coneDisc w z‖ * ‖1 - conj (coneDisc v w) * coneDisc v z‖ =
      ‖coneDisc v z - coneDisc v w‖ := by
  rw [coneDisc_sub_coneDisc hv hw hz, norm_neg, norm_mul, norm_mul, norm_conj_sub_div hv hw,
    mul_one]

theorem normSq_rot (v ω : ℂ) (hv : v ≠ 0) : normSq (conj v / v * ω) = normSq ω := by
  rw [map_mul, map_div₀, Complex.normSq_conj, div_self (normSq_eq_zero.not.2 hv), one_mul]

def coneHeight (v z : ℂ) : ℝ := v.im * (1 + ‖coneDisc v z‖) / (1 - ‖coneDisc v z‖)

def cuspZeroHeight (z : ℂ) : ℝ := normSq z / z.im

theorem cuspZeroHeight_pos {z : ℂ} (hz : 0 < z.im) : 0 < cuspZeroHeight z := by
  have : 0 < normSq z := normSq_pos.2 (fun h => by rw [h] at hz; simp at hz)
  unfold cuspZeroHeight
  positivity

theorem cuspZeroHeight_sub_im {z : ℂ} (hz : 0 < z.im) :
    cuspZeroHeight z - z.im = z.re ^ 2 * (1 / z.im) := by
  unfold cuspZeroHeight
  rw [normSq_apply]
  field_simp
  ring

theorem im_le_cuspZeroHeight {z : ℂ} (hz : 0 < z.im) : z.im ≤ cuspZeroHeight z := by
  have := cuspZeroHeight_sub_im hz
  have : 0 ≤ z.re ^ 2 * (1 / z.im) := by positivity
  linarith

theorem coneHeight_pos {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) : 0 < coneHeight v z := by
  have h := norm_coneDisc_lt_one hv hz
  have h0 := norm_nonneg (coneDisc v z)
  unfold coneHeight
  apply div_pos _ (by linarith)
  positivity

theorem le_coneHeight {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    v.im ≤ coneHeight v z := by
  have hr1 := norm_coneDisc_lt_one hv hz
  have hr0 := norm_nonneg (coneDisc v z)
  rw [coneHeight, le_div_iff₀ (by linarith)]
  nlinarith

theorem cuspZeroHeight_eq_coneDisc {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    cuspZeroHeight z =
      normSq (v - conj v * coneDisc v z) / (v.im * (1 - normSq (coneDisc v z))) := by
  have hN : normSq (1 - coneDisc v z) ≠ 0 := by
    rw [normSq_one_sub_coneDisc hv hz]
    have := normSq_sub_conj_pos hv hz
    positivity
  have hr : 1 - normSq (coneDisc v z) ≠ 0 := (sub_pos.2 (normSq_coneDisc_lt_one hv hz)).ne'
  have h1 : normSq z = normSq (v - conj v * coneDisc v z) / normSq (1 - coneDisc v z) := by
    rw [← mul_one_sub_coneDisc hv hz, map_mul]
    field_simp
  rw [cuspZeroHeight, h1, im_eq_coneDisc hv hz]
  field_simp

theorem height_identity_inf (a r X Y : ℝ) (hr : r ^ 2 = X ^ 2 + Y ^ 2) (hr1 : r < 1)
    (hrX : 0 < r + X) :
    a * (1 + r) / (1 - r) - a * (1 - r ^ 2) / ((1 - X) ^ 2 + Y ^ 2) =
      2 * a * (1 - r ^ 2) * Y ^ 2 / ((r + X) * (1 - r) ^ 2 * ((1 - X) ^ 2 + Y ^ 2)) := by
  have h1 : 0 < 1 - r := by linarith
  have hX : X < 1 := by nlinarith [sq_nonneg Y]
  have hN : 0 < (1 - X) ^ 2 + Y ^ 2 := by
    have : 0 < (1 - X) ^ 2 := by nlinarith
    positivity
  rw [div_sub_div _ _ h1.ne' hN.ne', div_eq_div_iff (by positivity) (by positivity)]
  have hY : Y ^ 2 = (r - X) * (r + X) := by nlinarith
  rw [hY]
  ring_nf

theorem height_identity_zero (r X Y : ℝ) (hr : r ^ 2 = X ^ 2 + Y ^ 2) (hr1 : r < 1)
    (hrX : 0 < r + X) :
    (1 + r) / (1 - r) * (((1 - X) ^ 2 + Y ^ 2) / (1 - r ^ 2)) - 1 =
      2 * Y ^ 2 / ((r + X) * (1 - r) ^ 2) := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 1 + r := by nlinarith [sq_nonneg X, sq_nonneg Y]
  have h3 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  rw [h3]
  field_simp
  have hY : Y ^ 2 = (r - X) * (r + X) := by nlinarith
  rw [hY]
  ring_nf

theorem coneHeight_sub_im {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im)
    (hX : 0 < ‖coneDisc v z‖ + (coneDisc v z).re) :
    coneHeight v z - z.im =
      2 * v.im * (1 - ‖coneDisc v z‖ ^ 2) * (coneDisc v z).im ^ 2 /
        ((‖coneDisc v z‖ + (coneDisc v z).re) * (1 - ‖coneDisc v z‖) ^ 2 *
          ((1 - (coneDisc v z).re) ^ 2 + (coneDisc v z).im ^ 2)) := by
  set ω := coneDisc v z with hω
  have hr : ‖ω‖ ^ 2 = ω.re ^ 2 + ω.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  have hN : normSq (1 - ω) = (1 - ω.re) ^ 2 + ω.im ^ 2 := by
    rw [normSq_apply]
    simp
    ring
  have him := im_eq_coneDisc hv hz
  rw [← hω, hN, ← Complex.sq_norm] at him
  rw [coneHeight, ← hω, him]
  exact height_identity_inf v.im ‖ω‖ ω.re ω.im hr (norm_coneDisc_lt_one hv hz) hX

theorem coneHeight_mul_cuspZero_sub {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im)
    (hX : 0 < ‖coneDisc v z‖ + (conj v / v * coneDisc v z).re) :
    coneHeight v z * cuspZeroHeight z - normSq v =
      normSq v * (2 * (conj v / v * coneDisc v z).im ^ 2 /
        ((‖coneDisc v z‖ + (conj v / v * coneDisc v z).re) * (1 - ‖coneDisc v z‖) ^ 2)) := by
  have hv0 : v ≠ 0 := fun h => by rw [h] at hv; simp at hv
  set ω := coneDisc v z with hω
  set ω' := conj v / v * ω with hω'
  have hn : ‖ω'‖ = ‖ω‖ := by
    rw [← Real.sqrt_sq (norm_nonneg ω'), ← Real.sqrt_sq (norm_nonneg ω), Complex.sq_norm,
      Complex.sq_norm, hω', normSq_rot v ω hv0]
  have hr : ‖ω‖ ^ 2 = ω'.re ^ 2 + ω'.im ^ 2 := by
    rw [← hn, Complex.sq_norm, normSq_apply]
    ring
  have hvw : v - conj v * ω = v * (1 - ω') := by
    rw [hω']
    field_simp
  have hN : normSq (1 - ω') = (1 - ω'.re) ^ 2 + ω'.im ^ 2 := by
    rw [normSq_apply]
    simp
    ring
  have hc := cuspZeroHeight_eq_coneDisc hv hz
  rw [← hω, hvw, map_mul, hN] at hc
  simp only [← Complex.sq_norm] at hc
  have hr1 := norm_coneDisc_lt_one hv hz
  rw [← hω] at hr1
  have hid := height_identity_zero ‖ω‖ ω'.re ω'.im hr hr1 hX
  have h1 : 0 < 1 - ‖ω‖ := by linarith
  have h2 : 0 < 1 - ‖ω‖ ^ 2 := by nlinarith [norm_nonneg ω]
  rw [coneHeight, ← hω, hc, ← hid, ← Complex.sq_norm v]
  field_simp

theorem product_identity_two (a b r μ t : ℝ) (hr : r < 1) (hμ : μ < 1) (ht : t < 1) :
    a * (1 + r) / (1 - r) * (b * (1 + μ) / (1 - μ)) - a * b * (1 + t) / (1 - t) =
      2 * a * b / (1 - t) * ((r + μ - t * (1 + r * μ)) / ((1 - r) * (1 - μ))) := by
  have h1 : 1 - r ≠ 0 := by linarith
  have h2 : 1 - μ ≠ 0 := by linarith
  have h3 : 1 - t ≠ 0 := by linarith
  field_simp
  ring

theorem bracket_identity (r μ t X Y : ℝ) (hr : r ^ 2 = X ^ 2 + Y ^ 2)
    (hμ : μ ^ 2 * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) = (X - t) ^ 2 + Y ^ 2)
    (hrX : 0 < r + X) (htX : 0 < 1 - t * X)
    (hμμ : 0 < μ + (t - X) / (1 - t * X)) :
    r + μ - t * (1 + r * μ) =
      Y ^ 2 * ((1 - t * μ) / (r + X) + (1 - t ^ 2) * (1 - 2 * t * X + t ^ 2) /
        ((1 - t * X) * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) * (μ + (t - X) / (1 - t * X)))) := by
  set μ₀ := (t - X) / (1 - t * X) with hμ₀
  have hD : 0 < (1 - t * X) ^ 2 + t ^ 2 * Y ^ 2 := by positivity
  have htX' : 1 - t * X ≠ 0 := htX.ne'
  have hD' : (1 - t * X) ^ 2 + t ^ 2 * Y ^ 2 ≠ 0 := hD.ne'
  have hμ₀' : μ₀ * (1 - t * X) = t - X := by
    rw [hμ₀]
    field_simp
  have e1 : r - X = Y ^ 2 / (r + X) := by
    rw [eq_div_iff hrX.ne']
    nlinarith
  have hsq : μ ^ 2 - μ₀ ^ 2 =
      Y ^ 2 * (1 - t ^ 2) * (1 - 2 * t * X + t ^ 2) /
        ((1 - t * X) ^ 2 * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2)) := by
    have hm : μ ^ 2 = ((X - t) ^ 2 + Y ^ 2) / ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) := by
      rw [eq_div_iff hD.ne']
      exact hμ
    rw [hm, hμ₀, div_pow, div_sub_div _ _ hD' (pow_ne_zero 2 htX'),
      div_eq_div_iff (mul_ne_zero hD' (pow_ne_zero 2 htX'))
        (mul_ne_zero (pow_ne_zero 2 htX') hD')]
    ring
  have e2 : μ - μ₀ =
      Y ^ 2 * (1 - t ^ 2) * (1 - 2 * t * X + t ^ 2) /
        ((1 - t * X) ^ 2 * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) * (μ + μ₀)) := by
    rw [← div_div, ← hsq, eq_div_iff hμμ.ne']
    ring
  have key : r + μ - t * (1 + r * μ) = (r - X) * (1 - t * μ) + (μ - μ₀) * (1 - t * X) := by
    linear_combination hμ₀'
  rw [key, e1, e2]
  field_simp

theorem mul_coneDisc_div_one_sub_coneDisc_sq {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    (v - conj v) * (coneDisc v z * I) / (1 - coneDisc v z) ^ 2 =
      (z - v) * (z - conj v) / (2 * v.im) := by
  have h1 := sub_conj_ne_zero hv hz
  have hb : (v - conj v) = 2 * v.im * I := by
    rw [Complex.sub_conj]
    push_cast
    ring
  have hb0 : (v.im : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  rw [one_sub_coneDisc hv hz, coneDisc, hb]
  field_simp

theorem im_sub_mul_sub_conj_div_two_im (v z : ℂ) (hv : 0 < v.im) :
    ((z - v) * (z - conj v) / (2 * v.im)).im = z.im * (z.re - v.re) / v.im := by
  have e : (z - v) * (z - conj v) / (2 * (v.im : ℂ)) =
      ((1 / (2 * v.im) : ℝ) : ℂ) * ((z - v) * (z - conj v)) := by
    push_cast
    ring
  rw [e, Complex.im_ofReal_mul]
  simp only [mul_im, sub_re, sub_im, conj_re, conj_im]
  field_simp
  ring

theorem re_sub_mul_sub_conj_div_two_im (v z : ℂ) (hv : 0 < v.im) :
    ((z - v) * (z - conj v) / (2 * v.im)).re =
      ((z.re - v.re) ^ 2 - z.im ^ 2 + v.im ^ 2) / (2 * v.im) := by
  have e : (z - v) * (z - conj v) / (2 * (v.im : ℂ)) =
      ((1 / (2 * v.im) : ℝ) : ℂ) * ((z - v) * (z - conj v)) := by
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul]
  simp only [mul_re, sub_re, sub_im, conj_re, conj_im]
  field_simp
  ring

theorem eq_of_coneDisc_eq_zero {v w : ℂ} (hv : 0 < v.im) (hw : 0 < w.im)
    (h : coneDisc v w = 0) : w = v := by
  rw [coneDisc, div_eq_zero_iff] at h
  rcases h with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (sub_conj_ne_zero hv hw)

theorem radial_coneVector_ne_zero {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) (hzv : z ≠ v) :
    (z - v) * (normSq (z - conj v) : ℂ) - (z - conj v) * (normSq (z - v) : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sub_re, mul_re, ofReal_re, ofReal_im, conj_re, conj_im, sub_im, mul_im, mul_zero,
    sub_zero, zero_re, zero_im, normSq_apply] at hre him
  have hx : z.re = v.re := by
    have : (z.re - v.re) * (4 * z.im * v.im) = 0 := by linarith only [hre]
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith only [h1]
    · nlinarith only [h1, mul_pos hz hv]
  rw [hx] at him
  have hy : z.im = v.im := by
    have : (z.im - v.im) * (z.im + v.im) * (2 * v.im) = 0 := by nlinarith only [him]
    rcases mul_eq_zero.1 this with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · linarith only [h2]
      · linarith only [h2, hz, hv]
    · linarith only [h1, hv]
  exact hzv (Complex.ext hx hy)

theorem coneHeight_horizontal_deriv_factor_neg {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) (hzv : z ≠ v) :
    -(4 * z.im * v.im) / ((1 - ‖coneDisc v z‖) ^ 2 * ‖coneDisc v z‖ * normSq (z - conj v)) < 0 := by
  have hr1 := norm_coneDisc_lt_one hv hz
  have hr0 : 0 < ‖coneDisc v z‖ := by
    rw [norm_pos_iff]
    intro hzero
    exact hzv (eq_of_coneDisc_eq_zero hv hz hzero)
  have hN := normSq_sub_conj_pos hv hz
  have h1 : 0 < 1 - ‖coneDisc v z‖ := by linarith
  apply div_neg_of_neg_of_pos (by nlinarith)
  positivity

theorem cayley_fraction_chart_eq {r y a Np Nm : ℝ} (hr : r < 1) (h1 : r ^ 2 * Np = Nm)
    (h2 : Np = Nm + 4 * y * a) :
    a * (1 + r) / (1 - r) * (Nm + Np) =
      2 * y * ((a * (1 + r) / (1 - r)) ^ 2 + a ^ 2) := by
  have h0 : (1 - r) ≠ 0 := by linarith
  subst h1
  field_simp
  linear_combination (a * (1 + r ^ 2)) * h2

theorem cayley_radial_inv {y₁ r : ℝ} (hy : 0 < y₁) (hr : r < 1) (hr0 : 0 ≤ r) :
    (y₁ * (1 + r) / (1 - r) - y₁) / (y₁ * (1 + r) / (1 - r) + y₁) = r := by
  have h1 : 1 - r ≠ 0 := by linarith
  have h2 : y₁ * (1 + r) / (1 - r) + y₁ ≠ 0 := by
    have : 0 < y₁ * (1 + r) / (1 - r) := by
      apply div_pos (by nlinarith) (by linarith)
    linarith
  rw [div_eq_iff h2]
  field_simp
  ring

theorem coneHeight_mul_normSq_add {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    coneHeight v z * (normSq (z - v) + normSq (z - conj v)) =
      2 * z.im * (coneHeight v z ^ 2 + v.im ^ 2) := by
  have hr1 := norm_coneDisc_lt_one hv hz
  have hNp := normSq_sub_conj_pos hv hz
  have h1 : ‖coneDisc v z‖ ^ 2 * normSq (z - conj v) = normSq (z - v) := by
    rw [Complex.sq_norm, normSq_coneDisc]
    field_simp
  have h2 := normSq_sub_conj_eq v z
  exact cayley_fraction_chart_eq hr1 h1 h2

theorem cuspZeroHeight_of_re_eq_zero {z : ℂ} (hx : z.re = 0) (hz : 0 < z.im) :
    cuspZeroHeight z = z.im := by
  rw [cuspZeroHeight, normSq_apply, hx]
  field_simp
  ring

theorem continuousOn_coneDisc {v : ℂ} (hv : 0 < v.im) :
    ContinuousOn (coneDisc v) {z | 0 < z.im} := by
  intro z hz
  exact ((continuous_id.sub continuous_const).continuousAt.div
    (continuous_id.sub continuous_const).continuousAt (sub_conj_ne_zero hv hz)).continuousWithinAt

theorem continuousAt_coneDisc {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    ContinuousAt (coneDisc v) z :=
  (continuousOn_coneDisc hv).continuousAt ((isOpen_lt continuous_const continuous_im).mem_nhds hz)

open scoped ContDiff

theorem continuousAt_cuspZeroHeight {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt cuspZeroHeight z := by
  unfold cuspZeroHeight
  simp only [normSq_apply]
  exact ((continuous_re.mul continuous_re).add (continuous_im.mul continuous_im)).continuousAt.div
    continuous_im.continuousAt hz.ne'

theorem contDiffAt_cuspZeroHeight {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ cuspZeroHeight z := by
  have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => normSq u) z := by
    have : (fun u : ℂ => normSq u) = fun u => u.re * u.re + u.im * u.im := by
      funext u
      rw [normSq_apply]
    rw [this]
    exact ((reCLM.contDiff.contDiffAt.mul reCLM.contDiff.contDiffAt).add
      (imCLM.contDiff.contDiffAt.mul imCLM.contDiff.contDiffAt))
  exact h1.div imCLM.contDiff.contDiffAt hz.ne'

theorem hasDerivAt_cuspZeroHeight_horizontal (z : ℂ) :
    HasDerivAt (fun t : ℝ => cuspZeroHeight (z + t)) (2 * z.re / z.im) 0 := by
  have h : (fun t : ℝ => cuspZeroHeight (z + t)) =
      fun t : ℝ => ((z.re + t) ^ 2 + z.im ^ 2) / z.im := by
    funext t
    simp [cuspZeroHeight, normSq_apply]
    ring
  rw [h]
  have := (((hasDerivAt_id' (0 : ℝ)).const_add z.re).pow 2 |>.add_const (z.im ^ 2)).div_const z.im
  convert this using 1
  simp

theorem contDiffAt_real_coneDisc {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (coneDisc v) z := by
  have h := sub_conj_ne_zero hv hz
  exact ((contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const)
    h).restrict_scalars ℝ

theorem contDiffAt_coneHeight {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) (hzv : z ≠ v) :
    ContDiffAt ℝ ∞ (coneHeight v) z := by
  have hd : ContDiffAt ℝ ∞ (coneDisc v) z := contDiffAt_real_coneDisc hv hz
  have hne : coneDisc v z ≠ 0 := div_ne_zero (sub_ne_zero.2 hzv) (sub_conj_ne_zero hv hz)
  have h := hd.norm ℝ hne
  have h1 : 1 - ‖coneDisc v z‖ ≠ 0 := (sub_pos.2 (norm_coneDisc_lt_one hv hz)).ne'
  exact (contDiffAt_const.mul (contDiffAt_const.add h)).div (contDiffAt_const.sub h) h1

theorem hasDerivAt_coneHeight_horizontal {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im)
    (hzv : z ≠ v) :
    HasDerivAt (fun t : ℝ => coneHeight v (z + t))
      ((coneDisc v z).im * (-(4 * z.im * v.im) /
        ((1 - ‖coneDisc v z‖) ^ 2 * ‖coneDisc v z‖ * normSq (z - conj v)))) 0 := by
  set x := z.re
  set y := z.im
  let N : ℝ → ℝ := fun t => (x + t - v.re) ^ 2 + (y - v.im) ^ 2
  let D : ℝ → ℝ := fun t => (x + t - v.re) ^ 2 + (y + v.im) ^ 2
  have hN : ∀ t : ℝ, normSq (z + t - v) = N t := fun t => by
    simp only [N, normSq_apply, sub_re, add_re, ofReal_re, sub_im, add_im, ofReal_im, add_zero, x,
      y]
    ring
  have hD : ∀ t : ℝ, normSq (z + t - conj v) = D t := fun t => by
    simp only [D, normSq_apply, sub_re, add_re, ofReal_re, conj_re, sub_im, add_im, ofReal_im,
      conj_im, add_zero, x, y]
    ring
  have hDpos : ∀ t, 0 < D t := fun t => by
    simp only [D]
    have : 0 < y + v.im := by linarith
    positivity
  have hN0 : 0 < N 0 := by
    have h := normSq_pos.2 (sub_ne_zero.2 hzv)
    rw [← hN 0]
    simpa using h
  set r := ‖coneDisc v z‖ with hr
  have hnorm (w : ℂ) :
      ‖coneDisc v w‖ = Real.sqrt (normSq (w - v) / normSq (w - conj v)) := by
    rw [← normSq_coneDisc, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
  have hrt : ∀ t : ℝ, ‖coneDisc v (z + t)‖ = Real.sqrt (N t / D t) := fun t => by
    rw [hnorm (z + t), hN, hD]
  have hr0 : r = Real.sqrt (N 0 / D 0) := by rw [hr, ← hrt 0]; simp
  have hrpos : 0 < r := by rw [hr0]; exact Real.sqrt_pos.2 (div_pos hN0 (hDpos 0))
  have hr1 : r < 1 := norm_coneDisc_lt_one hv hz
  have hND : HasDerivAt (fun t => N t / D t)
      (2 * (x - v.re) * (4 * y * v.im) / D 0 ^ 2) 0 := by
    have h1 : HasDerivAt N (2 * (x - v.re)) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).const_add x |>.sub_const v.re).pow 2 |>.add_const
        ((y - v.im) ^ 2)
      convert this using 1
      simp
    have h2 : HasDerivAt D (2 * (x - v.re)) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).const_add x |>.sub_const v.re).pow 2 |>.add_const
        ((y + v.im) ^ 2)
      convert this using 1
      simp
    have := h1.div h2 (hDpos 0).ne'
    refine this.congr_deriv ?_
    simp only [N, D, add_zero]
    field_simp
    ring
  have hsq : HasDerivAt (fun t => Real.sqrt (N t / D t))
      (2 * (x - v.re) * (4 * y * v.im) / D 0 ^ 2 / (2 * r)) 0 := by
    have := hND.sqrt (div_pos hN0 (hDpos 0)).ne'
    rw [← hr0] at this
    exact this
  have hη : HasDerivAt (fun t : ℝ => v.im * (1 + Real.sqrt (N t / D t)) /
      (1 - Real.sqrt (N t / D t)))
      (v.im * 2 / (1 - r) ^ 2 * (2 * (x - v.re) * (4 * y * v.im) / D 0 ^ 2 / (2 * r))) 0 := by
    have h1 := (hsq.const_add 1).const_mul v.im
    have h2 := hsq.const_sub 1
    have h1r : 1 - Real.sqrt (N 0 / D 0) ≠ 0 := by rw [← hr0]; linarith
    have := h1.div h2 h1r
    refine this.congr_deriv ?_
    rw [← hr0]
    field_simp
    ring
  have heq : (fun t : ℝ => coneHeight v (z + t)) =
      fun t : ℝ => v.im * (1 + Real.sqrt (N t / D t)) / (1 - Real.sqrt (N t / D t)) := by
    funext t
    rw [coneHeight, hrt]
  rw [heq]
  refine hη.congr_deriv ?_
  have hIm := im_coneDisc_mul v z
  have hD0 : D 0 = normSq (z - conj v) := by rw [← hD 0]; simp
  rw [← hD0] at hIm
  rw [← hD0]
  have hDp := hDpos 0
  have : (coneDisc v z).im = 2 * v.im * (v.re - x) / D 0 := by
    rw [eq_div_iff hDp.ne']
    exact hIm
  rw [this]
  field_simp
  ring

theorem exists_hasDerivAt_coneHeight_horizontal_nonneg {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im)
    (hzv : z ≠ v) (hx : v.re ≤ z.re) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun t : ℝ => coneHeight v (z + t)) d 0 := by
  have hderiv := hasDerivAt_coneHeight_horizontal hv hz hzv
  refine ⟨_, ?_, hderiv⟩
  have hf := coneHeight_horizontal_deriv_factor_neg hv hz hzv
  have hN := normSq_sub_conj_pos hv hz
  have hI : (coneDisc v z).im ≤ 0 := by
    have e := im_coneDisc_mul v z
    by_contra hc
    have : 0 < (coneDisc v z).im * normSq (z - conj v) := mul_pos (not_le.1 hc) hN
    nlinarith
  exact mul_nonneg_of_nonpos_of_nonpos hI hf.le

theorem exists_hasDerivAt_coneHeight_horizontal_nonpos {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im)
    (hzv : z ≠ v) (hx : z.re ≤ v.re) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (fun t : ℝ => coneHeight v (z + t)) d 0 := by
  let z' : ℂ := 2 * (v.re : ℂ) - conj z
  have hz' : 0 < z'.im := by
    simpa [z'] using hz
  have hzv' : z' ≠ v := by
    intro h
    have h0 : coneDisc v z' = 0 := by rw [h, coneDisc_self]
    rw [show z' = 2 * (v.re : ℂ) - conj z from rfl, coneDisc_vertical] at h0
    have hz0 : coneDisc v z = 0 := by simpa using h0
    exact hzv (eq_of_coneDisc_eq_zero hv hz hz0)
  have hx' : v.re ≤ z'.re := by
    simp [z']
    linarith
  obtain ⟨d, hd, hderiv⟩ := exists_hasDerivAt_coneHeight_horizontal_nonneg hv hz' hzv' hx'
  have hcone : ∀ w : ℂ, coneHeight v (2 * (v.re : ℂ) - conj w) = coneHeight v w := by
    intro w
    simp [coneHeight, coneDisc_vertical]
  have hfun : (fun t : ℝ => coneHeight v (z' + (-t))) = fun t : ℝ => coneHeight v (z + t) := by
    funext t
    have harg : z' + (-t) = 2 * (v.re : ℂ) - conj (z + t) := by
      simp [z', map_add]
      ring
    rw [harg]
    exact hcone (z + t)
  have hcomp : HasDerivAt (fun t : ℝ => coneHeight v (z' + (-t))) (-d) 0 := by
    have hderiv' : HasDerivAt (fun t : ℝ => coneHeight v (z' + t)) d (-0) := by
      simpa using hderiv
    have h := hderiv'.comp 0 (hasDerivAt_neg' (x := 0))
    convert h using 1
    · ext t
      simp
    · ring
  rw [hfun] at hcomp
  exact ⟨-d, by linarith, hcomp⟩

theorem hasDerivAt_coneDisc {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    HasDerivAt (coneDisc v) ((v - conj v) / (z - conj v) ^ 2) z := by
  have h := sub_conj_ne_zero hv hz
  have h1 : HasDerivAt (fun w : ℂ => w - v) 1 z := (hasDerivAt_id z).sub_const v
  have h2 : HasDerivAt (fun w : ℂ => w - conj v) 1 z := (hasDerivAt_id z).sub_const (conj v)
  have e : (v - conj v) / (z - conj v) ^ 2 =
      (1 * (z - conj v) - (z - v) * 1) / (z - conj v) ^ 2 := by
    congr 1
    ring
  rw [e]
  exact h1.div h2 h

theorem contDiffAt_coneDisc {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) :
    ContDiffAt ℂ ∞ (coneDisc v) z := by
  have h := sub_conj_ne_zero hv hz
  exact (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const) h

theorem exists_ball_coneDisc_subset {v : ℂ} (hv : 0 < v.im) {S : Set ℂ} (hS : S ∈ 𝓝 v) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z : ℂ, 0 < z.im → ‖coneDisc v z‖ < r → z ∈ S := by
  set h : ℂ → ℂ := fun w => (v - conj v * w) / (1 - w)
  have hcont : ContinuousAt h 0 := by
    apply ContinuousAt.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (continuousAt_const.sub continuousAt_id)
    simp
  have h0 : h 0 = v := by simp [h]
  rw [← h0] at hS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds hS)
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun z hz hω => ?_⟩
  have hω1 : ‖coneDisc v z‖ < 1 := lt_of_lt_of_le hω (min_le_right _ _)
  have hne : 1 - coneDisc v z ≠ 0 := by
    intro h1
    have : coneDisc v z = 1 := (sub_eq_zero.1 h1).symm
    rw [this, norm_one] at hω1
    exact lt_irrefl _ hω1
  have hz' : h (coneDisc v z) = z := by
    simp only [h]
    rw [div_eq_iff hne, mul_one_sub_coneDisc hv hz]
  have hmem : coneDisc v z ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hω (min_le_left _ _)
  have := hball hmem
  rw [Set.mem_preimage, hz'] at this
  exact this

theorem isOpen_preimage_coneDisc_inter_upper {v : ℂ} (hv : 0 < v.im) {S : Set ℂ} (hS : IsOpen S) :
    IsOpen {z : ℂ | 0 < z.im ∧ coneDisc v z ∈ S} := by
  exact (continuousOn_coneDisc hv).isOpen_inter_preimage (isOpen_lt continuous_const continuous_im) hS

theorem coneDisc_of_re_eq (v : ℂ) (y : ℝ) :
    coneDisc v ((v.re : ℂ) + y * I) = (((y - v.im) / (y + v.im) : ℝ) : ℂ) := by
  unfold coneDisc
  have hden : (v.re : ℂ) + y * I - conj v = ((y + v.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hnum : (v.re : ℂ) + y * I - v = ((y - v.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hden, hnum, mul_div_mul_right _ _ I_ne_zero]
  push_cast
  ring

def mulLeftEquiv (d : ℂ) (hd : d ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd)).restrictScalars ℝ

theorem mulLeftEquiv_apply (d : ℂ) (hd : d ≠ 0) (w : ℂ) : mulLeftEquiv d hd w = w * d := rfl

theorem isLocalDiffeomorphAt_coneDisc_prod {v z : ℂ} (hv : 0 < v.im) (hz : 0 < z.im) (s : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞
      (fun y : ℂ × ℝ => (coneDisc v y.1, y.2)) (z, s) := by
  set d := (v - conj v) / (z - conj v) ^ 2 with hd
  have hd0 : d ≠ 0 := by
    have h2 : v - conj v ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    exact div_ne_zero h2 (pow_ne_zero _ (sub_conj_ne_zero hv hz))
  refine
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    _ (U := {y : ℂ × ℝ | 0 < y.1.im}) ?_ ?_ (z, s) hz
    ((mulLeftEquiv d hd0).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) ?_
  · rw [contMDiffOn_iff_contDiffOn]
    intro y hy
    exact ((((contDiffAt_coneDisc hv hy).restrict_scalars ℝ).comp y contDiffAt_fst).prodMk
      contDiffAt_snd).contDiffWithinAt
  · exact isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  · refine HasFDerivAt.hasMFDerivAt ?_
    have hfst : HasFDerivAt (Prod.fst : ℂ × ℝ → ℂ) (ContinuousLinearMap.fst ℝ ℂ ℝ) (z, s) :=
      hasFDerivAt_fst
    have h1 : HasFDerivAt (coneDisc v ∘ Prod.fst)
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ).comp
          (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, s) :=
      ((hasDerivAt_coneDisc hv hz).hasFDerivAt.restrictScalars ℝ).comp (z, s) hfst
    have h2 : HasFDerivAt (fun y : ℂ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) (z, s) :=
      hasFDerivAt_snd
    have hA : ((mulLeftEquiv d hd0).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) :
        ℂ × ℝ →L[ℝ] ℂ × ℝ) =
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ).comp
          (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod (ContinuousLinearMap.snd ℝ ℂ ℝ) := by
      refine ContinuousLinearMap.ext fun y => Prod.ext ?_ ?_
      · simp [mulLeftEquiv_apply]
      · simp
    exact (h1.prodMk h2).congr_fderiv hA.symm

end DifferentialGeometry.Geometry.Hyperbolic
