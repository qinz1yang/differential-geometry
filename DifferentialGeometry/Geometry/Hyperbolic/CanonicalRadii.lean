module

public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Hyperbolic

def cay (t : ℝ) : ℝ := (1 + t) / (1 - t)

def uncay (q : ℝ) : ℝ := (q - 1) / (q + 1)

theorem cay_pos {t : ℝ} (h0 : -1 < t) (h1 : t < 1) : 0 < cay t :=
  div_pos (by linarith) (by linarith)

theorem uncay_cay {t : ℝ} (h1 : t < 1) : uncay (cay t) = t := by
  have h : (1 : ℝ) - t ≠ 0 := by linarith
  unfold uncay cay
  rw [div_sub_one h, div_add_one h, div_div_div_cancel_right₀ h]
  rw [div_eq_iff (by linarith)]
  ring

theorem oplus_uncay {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    oplus (uncay p) (uncay q) = uncay (p * q) := by
  unfold oplus uncay
  have h1 : p + 1 ≠ 0 := by linarith
  have h2 : q + 1 ≠ 0 := by linarith
  have h3 : 0 < p * q := mul_pos hp hq
  have h4 : 1 + (p - 1) / (p + 1) * ((q - 1) / (q + 1)) =
      2 * (p * q + 1) / ((p + 1) * (q + 1)) := by
    field_simp
    ring
  rw [h4, div_add_div _ _ h1 h2, div_div_div_cancel_right₀ (mul_ne_zero h1 h2),
    div_eq_div_iff (by positivity) (by linarith)]
  ring

def radTan (a b c : ℝ) : ℝ := uncay (Real.sqrt (cay a * cay b / cay c))

theorem oplus_radTan {a b c : ℝ} (ha0 : -1 < a) (ha1 : a < 1) (hb0 : -1 < b) (hb1 : b < 1)
    (hc0 : -1 < c) (hc1 : c < 1) : oplus (radTan a b c) (radTan a c b) = a := by
  have pa := cay_pos ha0 ha1
  have pb := cay_pos hb0 hb1
  have pc := cay_pos hc0 hc1
  rw [radTan, radTan, oplus_uncay (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_pos.2 (by positivity)), ← Real.sqrt_mul (by positivity)]
  have e : cay a * cay b / cay c * (cay a * cay c / cay b) = cay a ^ 2 := by
    field_simp
  rw [e, Real.sqrt_sq pa.le, uncay_cay ha1]

theorem uncay_lt_one {q : ℝ} (hq : 0 < q) : uncay q < 1 := by
  unfold uncay
  rw [div_lt_one (by linarith)]
  linarith

theorem neg_one_lt_uncay {q : ℝ} (hq : 0 < q) : -1 < uncay q := by
  unfold uncay
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem uncay_pos {q : ℝ} (hq : 1 < q) : 0 < uncay q :=
  div_pos (by linarith) (by linarith)

theorem cay_mul_cay {a b : ℝ} (ha0 : -1 < a) (ha1 : a < 1) (hb0 : -1 < b) (hb1 : b < 1) :
    cay a * cay b = cay (oplus a b) := by
  have hab : 0 < 1 + a * b := by nlinarith
  unfold cay oplus
  have e1 : 1 + (a + b) / (1 + a * b) = (1 + a) * (1 + b) / (1 + a * b) := by
    field_simp
    ring
  have e2 : 1 - (a + b) / (1 + a * b) = (1 - a) * (1 - b) / (1 + a * b) := by
    field_simp
    ring
  rw [e1, e2, div_div_div_cancel_right₀ hab.ne', div_mul_div_comm]

theorem cay_lt_cay {a b : ℝ} (hb : b < 1) (hab : a < b) : cay a < cay b := by
  unfold cay
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem radTan_comm (a b c : ℝ) : radTan a b c = radTan b a c := by
  rw [radTan, radTan, mul_comm (cay a)]

theorem radTan_lt_one (a b c : ℝ) : radTan a b c < 1 := by
  unfold radTan uncay
  have h := Real.sqrt_nonneg (cay a * cay b / cay c)
  rw [div_lt_one (by linarith)]
  linarith

theorem radTan_pos {a b c : ℝ} (ha0 : -1 < a) (ha1 : a < 1) (hb0 : -1 < b) (hb1 : b < 1)
    (hc0 : -1 < c) (hc1 : c < 1) (h : c < oplus a b)
    (hab1 : oplus a b < 1) : 0 < radTan a b c := by
  have pa := cay_pos ha0 ha1
  have pb := cay_pos hb0 hb1
  have pc := cay_pos hc0 hc1
  apply uncay_pos
  rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div pc, cay_mul_cay ha0 ha1 hb0 hb1]
  exact cay_lt_cay hab1 h

end DifferentialGeometry.Geometry.Hyperbolic
