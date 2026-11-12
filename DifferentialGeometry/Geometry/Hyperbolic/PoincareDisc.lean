module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Geometry.Hyperbolic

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

end DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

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

def coneHeight (v z : ℂ) : ℝ := v.im * (1 + ‖coneDisc v z‖) / (1 - ‖coneDisc v z‖)

def cuspZeroHeight (z : ℂ) : ℝ := normSq z / z.im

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

theorem normSq_rot (v ω : ℂ) (hv : v ≠ 0) : normSq (conj v / v * ω) = normSq ω := by
  rw [map_mul, map_div₀, Complex.normSq_conj, div_self (normSq_eq_zero.not.2 hv), one_mul]

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Topology.ThreeManifold.Seifert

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

end DifferentialGeometry.Geometry.Hyperbolic
