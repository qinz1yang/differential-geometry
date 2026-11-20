module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import DifferentialGeometry.Geometry.Hyperbolic.TriangleTrig
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

def oplus (a b : ℝ) : ℝ := (a + b) / (1 + a * b)

theorem oplus_comm (a b : ℝ) : Geometry.Hyperbolic.oplus a b = Geometry.Hyperbolic.oplus b a := by
  rw [Geometry.Hyperbolic.oplus, Geometry.Hyperbolic.oplus, add_comm, mul_comm]

def canonForm (τ ϖ : ℝ) : ℝ := (ϖ - τ) / (1 - ϖ * τ)

theorem oplus_lt_one {a b : ℝ} (ha1 : a < 1) (hb1 : b < 1) (hab : 0 < 1 + a * b) :
    oplus a b < 1 := by
  rw [oplus, div_lt_one hab]
  nlinarith

theorem normSq_lt_one_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : normSq z < 1 := by
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg z]

theorem norm_conj_mul_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖conj a * z‖ < 1 := by
  rw [norm_mul, Complex.norm_conj]
  nlinarith [norm_nonneg a, norm_nonneg z]

private theorem one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - conj a * z ≠ 0 := by
  intro h
  have h1 : conj a * z = 1 := (sub_eq_zero.1 h).symm
  have := norm_conj_mul_lt_one ha hz
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

theorem one_sub_normSq_mob {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    1 - normSq (diskMoebius a z) = (1 - normSq a) * (1 - normSq z) / normSq (1 - conj a * z) := by
  have hp : normSq (1 - conj a * z) ≠ 0 := normSq_eq_zero.not.2 h
  rw [diskMoebius, map_div₀, eq_div_iff hp, sub_mul, div_mul_cancel₀ _ hp, one_mul,
    ← Complex.normSq_diskMoebius_identity]

theorem normSq_diskMoebius_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    normSq (diskMoebius a z) < 1 := by
  have h := one_sub_normSq_mob (one_sub_conj_mul_ne_zero ha hz)
  have h1 := normSq_lt_one_of_norm_lt ha
  have h2 := normSq_lt_one_of_norm_lt hz
  have hp : 0 < normSq (1 - conj a * z) := normSq_pos.2 (one_sub_conj_mul_ne_zero ha hz)
  have : 0 < (1 - normSq a) * (1 - normSq z) / normSq (1 - conj a * z) := by
    apply div_pos _ hp
    nlinarith
  linarith

private theorem norm_mob_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskMoebius a z‖ < 1 := by
  have h := normSq_diskMoebius_lt_one ha hz
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg (diskMoebius a z)]

theorem normSq_diskMoebius_eq (p W : ℂ) :
    normSq (diskMoebius p W) = normSq (W - p) / normSq (1 - conj p * W) := by
  rw [diskMoebius, map_div₀]

theorem diskMoebius_ofReal (t x : ℝ) :
    diskMoebius (t : ℂ) (x : ℂ) = (((x - t) / (1 - t * x) : ℝ) : ℂ) := by
  rw [diskMoebius, Complex.conj_ofReal]
  push_cast
  rfl

theorem normSq_one_sub_ofReal_mul (t : ℝ) (W : ℂ) :
    normSq (1 - (t : ℂ) * W) = (1 - t * W.re) ^ 2 + t ^ 2 * W.im ^ 2 := by
  rw [normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
    sub_zero, zero_sub]
  ring

private theorem norm_mob_ofReal_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {W : ℂ}
    (hW : ‖W‖ < 1) : ‖diskMoebius (t : ℂ) W‖ < 1 := by
  apply norm_mob_lt_one _ hW
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  exact ht1

theorem one_sub_ofReal_mul_ne_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {W : ℂ}
    (hW : ‖W‖ < 1) : 1 - (t : ℂ) * W ≠ 0 := by
  have := one_sub_conj_mul_ne_zero (a := (t : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1) hW
  rwa [Complex.conj_ofReal] at this

def bracketCof (t X Y r m : ℝ) : ℝ :=
  (1 - t * m) / (r + X) +
    (1 - t ^ 2) * (1 - 2 * t * X + t ^ 2) /
      (((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) * (m * (1 - t * X) + t - X))

def pairCof (t a b : ℝ) (W : ℂ) : ℝ :=
  (1 + a * b) / ((1 - ‖W‖ * a) * (1 - ‖diskMoebius (t : ℂ) W‖ * b)) *
    bracketCof t W.re W.im ‖W‖ ‖diskMoebius (t : ℂ) W‖

def pairDom (t : ℝ) : Set ℂ :=
  {W | ‖W‖ < 1 ∧ 0 < ‖W‖ + W.re ∧ 0 < ‖diskMoebius (t : ℂ) W‖ * (1 - t * W.re) + t - W.re}

private theorem canon_add_aux {a b x y t : ℝ} (ht : oplus x y = t) (hxy : 0 < 1 + x * y)
    (ha : 1 - a * x ≠ 0) (hb : 1 - b * y ≠ 0) :
    (a - x) / (1 - a * x) + (b - y) / (1 - b * y) =
      (1 + x * y) / ((1 - a * x) * (1 - b * y)) * (a + b - t * (1 + a * b)) := by
  rw [← ht, oplus]
  field_simp
  ring

private theorem bracket_identity_real {t X Y r m : ℝ} (hr : r ^ 2 = X ^ 2 + Y ^ 2)
    (hm : m ^ 2 * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) = (X - t) ^ 2 + Y ^ 2)
    (hN : 0 < (1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) (h1 : 0 < r + X)
    (h2 : 0 < m * (1 - t * X) + t - X) :
    r + m - t * (1 + r * m) = Y ^ 2 * bracketCof t X Y r m := by
  have e1 : r - X = Y ^ 2 / (r + X) := by
    rw [eq_div_iff h1.ne']
    nlinarith
  have e2 : m * (1 - t * X) - (t - X) = Y ^ 2 * ((1 - t ^ 2) * (1 - 2 * t * X + t ^ 2)) /
      (((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) * (m * (1 - t * X) + t - X)) := by
    rw [eq_div_iff (mul_pos hN h2).ne']
    linear_combination (1 - t * X) ^ 2 * hm
  have e : r + m - t * (1 + r * m) = (1 - t * m) * (r - X) + (m * (1 - t * X) - (t - X)) := by
    ring
  rw [e, e1, e2, bracketCof]
  ring

theorem bracketCof_pos {t X Y r m : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hX : X < 1)
    (hm1 : m < 1) (hN : 0 < (1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) (h1 : 0 < r + X)
    (h2 : 0 < m * (1 - t * X) + t - X) : 0 < bracketCof t X Y r m := by
  unfold bracketCof
  have a1 : 0 < 1 - t * m := by nlinarith
  have a2 : 0 < 1 - t ^ 2 := by nlinarith
  have a3 : 0 < 1 - 2 * t * X + t ^ 2 := by nlinarith
  positivity

theorem bracket_sq_eq {t X Y m : ℝ}
    (hm : m ^ 2 * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) = (X - t) ^ 2 + Y ^ 2) :
    ((m * (1 - t * X)) ^ 2 - (t - X) ^ 2) * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) =
      Y ^ 2 * ((1 - t ^ 2) * (1 - 2 * t * X + t ^ 2)) := by
  linear_combination (1 - t * X) ^ 2 * hm

theorem sq_sub_le_mul_sq_of_bracket {t X Y m : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hX : X < 1)
    (hm : m ^ 2 * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) = (X - t) ^ 2 + Y ^ 2) :
    (t - X) ^ 2 ≤ (m * (1 - t * X)) ^ 2 := by
  have hD : 0 < 1 - t * X := by nlinarith
  have hN : 0 < (1 - t * X) ^ 2 + t ^ 2 * Y ^ 2 := by positivity
  have a2 : 0 < 1 - t ^ 2 := by nlinarith
  have a3 : 0 < 1 - 2 * t * X + t ^ 2 := by nlinarith
  have key := bracket_sq_eq hm
  by_contra hc
  push Not at hc
  have h1 : ((m * (1 - t * X)) ^ 2 - (t - X) ^ 2) * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hN
  have : 0 ≤ Y ^ 2 * ((1 - t ^ 2) * (1 - 2 * t * X + t ^ 2)) := by positivity
  linarith

theorem sq_sub_lt_mul_sq_of_bracket {t X Y m : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hX : X < 1)
    (hY : Y ≠ 0)
    (hm : m ^ 2 * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) = (X - t) ^ 2 + Y ^ 2) :
    (t - X) ^ 2 < (m * (1 - t * X)) ^ 2 := by
  have hD : 0 < 1 - t * X := by nlinarith
  have hN : 0 < (1 - t * X) ^ 2 + t ^ 2 * Y ^ 2 := by positivity
  have a2 : 0 < 1 - t ^ 2 := by nlinarith
  have a3 : 0 < 1 - 2 * t * X + t ^ 2 := by nlinarith
  have key := bracket_sq_eq hm
  have hY2 : 0 < Y ^ 2 := by positivity
  have : 0 < Y ^ 2 * ((1 - t ^ 2) * (1 - 2 * t * X + t ^ 2)) := by positivity
  by_contra hc
  push Not at hc
  have h1 : ((m * (1 - t * X)) ^ 2 - (t - X) ^ 2) * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hN.le
  linarith

theorem bracket_den_nonneg_of_normSq {t X Y m : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hX : X < 1)
    (hm0 : 0 ≤ m) (hm : m ^ 2 * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) = (X - t) ^ 2 + Y ^ 2) :
    0 ≤ m * (1 - t * X) + t - X ∧ 0 ≤ m * (1 - t * X) - (t - X) := by
  have hD : 0 < 1 - t * X := by nlinarith
  have h := abs_le_of_sq_le_sq' (sq_sub_le_mul_sq_of_bracket ht0 ht1 hX hm) (by positivity)
  constructor <;> linarith [h.1, h.2]

theorem bracket_den_pos_of_im_ne_zero {t X Y m : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hX : X < 1)
    (hY : Y ≠ 0) (hm0 : 0 ≤ m)
    (hm : m ^ 2 * ((1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) = (X - t) ^ 2 + Y ^ 2) :
    0 < m * (1 - t * X) + t - X := by
  have hD : 0 < 1 - t * X := by nlinarith
  have h := abs_lt_of_sq_lt_sq' (sq_sub_lt_mul_sq_of_bracket ht0 ht1 hX hY hm) (by positivity)
  linarith [h.1]

theorem bracket_den_pos_of_re_lt {t X m : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hX : X < 1)
    (hXt : X < t) (hm0 : 0 ≤ m) : 0 < m * (1 - t * X) + t - X := by
  have hD : 0 < 1 - t * X := by nlinarith
  have := mul_nonneg hm0 hD.le
  linarith

theorem canonForm_oplus {a b : ℝ} (ha1 : a < 1) (ha0 : -1 < a) (hab : 0 < 1 + a * b) :
    canonForm a (oplus a b) = b := by
  have h1 : 1 - a ^ 2 ≠ 0 := by nlinarith
  rw [canonForm, oplus]
  have e1 : (a + b) / (1 + a * b) - a = b * (1 - a ^ 2) / (1 + a * b) := by
    field_simp
    ring
  have e2 : 1 - (a + b) / (1 + a * b) * a = (1 - a ^ 2) / (1 + a * b) := by
    field_simp
    ring
  rw [e1, e2, div_div_div_cancel_right₀ hab.ne', mul_div_assoc, div_self h1, mul_one]

theorem outside_of_canonForm {τ e ϖ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (he : e ≤ τ)
    (hϖ1 : ϖ < 1) (hc : -e ≤ canonForm τ ϖ) :
    (τ - e) ^ 2 ≤ (1 - τ * e) ^ 2 * ϖ ^ 2 := by
  have hD : 0 < 1 - ϖ * τ := by nlinarith only [hτ0, hτ1, hϖ1]
  rw [canonForm, le_div_iff₀ hD] at hc
  have h1 : τ - e ≤ (1 - τ * e) * ϖ := by nlinarith only [hc]
  have h2 : 0 ≤ τ - e := by linarith only [he]
  have := pow_le_pow_left₀ h2 h1 2
  nlinarith only [this]

theorem canonForm_half_lt {τ e b : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hb0 : 0 ≤ b)
    (hb : 2 * b ≤ τ) (he0 : 0 ≤ e) (he : 4 * e ≤ τ) : canonForm τ b < -e := by
  have hD : 0 < 1 - b * τ := by nlinarith only [hτ0, hτ1, hb0, hb]
  rw [canonForm, div_lt_iff₀ hD]
  nlinarith only [hτ0, hτ1, hb0, hb, he0, he, mul_nonneg (mul_nonneg hb0 hτ0.le) he0]

theorem canonForm_le_of_triangle {τ ϖ r : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hϖ1 : ϖ < 1)
    (h : ϖ * (1 + τ * r) ≤ τ + r) : canonForm τ ϖ ≤ r := by
  have hD : 0 < 1 - ϖ * τ := by nlinarith only [hτ0, hτ1, hϖ1]
  rw [canonForm, div_le_iff₀ hD]
  nlinarith only [h]

theorem ge_of_canonForm {τ ϖ s : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ < 1)
    (hs : 0 ≤ s) (h : -s ≤ canonForm τ ϖ) : τ - s ≤ ϖ := by
  have hD : 0 < 1 - ϖ * τ := by nlinarith only [hτ0, hτ1, hϖ0, hϖ1]
  rw [canonForm, le_div_iff₀ hD] at h
  nlinarith only [h, hs, hϖ0, hτ0, mul_nonneg hs (mul_nonneg hϖ0 hτ0)]

theorem sub_div_one_add_mul_eq_of_add_eq_mul_one_sub_mul {t τ τ' : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (h : τ + τ' = t * (1 - τ * τ')) : (t - τ) / (1 + t * τ) = τ' := by
  rw [div_eq_iff (by positivity)]
  linear_combination (-1 : ℝ) * h

theorem pair_bracket {t a b : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : oplus a b = t) {W : ℂ} (hW : W ∈ pairDom t) :
    (‖W‖ - a) / (1 - ‖W‖ * a) + (‖diskMoebius (t : ℂ) W‖ - b) / (1 - ‖diskMoebius (t : ℂ) W‖ * b) =
      W.im ^ 2 * pairCof t a b W := by
  obtain ⟨hW1, h1, h2⟩ := hW
  have hm1 := norm_mob_ofReal_lt_one ht0 ht1 hW1
  have hne := one_sub_ofReal_mul_ne_zero ht0 ht1 hW1
  have hX : W.re < 1 := lt_of_le_of_lt (Complex.re_le_norm W) hW1
  have hD : 0 < 1 - t * W.re := by nlinarith
  have hN : 0 < (1 - t * W.re) ^ 2 + t ^ 2 * W.im ^ 2 := by positivity
  have hm := Complex.norm_diskMoebius_ofReal_sq hne
  have hr : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  have e1 : 1 - ‖W‖ * a ≠ 0 := by nlinarith [norm_nonneg W]
  have e2 : 1 - ‖diskMoebius (t : ℂ) W‖ * b ≠ 0 := by nlinarith [norm_nonneg (diskMoebius (t : ℂ) W)]
  rw [canon_add_aux hab (by nlinarith) e1 e2, pairCof,
    bracket_identity_real hr (by linear_combination hm) hN h1 h2]
  ring

theorem pairCof_pos {t a b : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) {W : ℂ} (hW : W ∈ pairDom t) : 0 < pairCof t a b W := by
  obtain ⟨hW1, h1, h2⟩ := hW
  have hm1 := norm_mob_ofReal_lt_one ht0 ht1 hW1
  have hX : W.re < 1 := lt_of_le_of_lt (Complex.re_le_norm W) hW1
  have hD : 0 < 1 - t * W.re := by nlinarith
  have hN : 0 < (1 - t * W.re) ^ 2 + t ^ 2 * W.im ^ 2 := by positivity
  have e1 : 0 < 1 - ‖W‖ * a := by nlinarith [norm_nonneg W]
  have e2 : 0 < 1 - ‖diskMoebius (t : ℂ) W‖ * b := by nlinarith [norm_nonneg (diskMoebius (t : ℂ) W)]
  unfold pairCof
  have := bracketCof_pos ht0 ht1 hX hm1 hN h1 h2
  have : 0 < 1 + a * b := by positivity
  positivity

theorem normSq_circle_placement_eq {a b c α γ : ℝ}
    (h : (b : ℂ) * exp ((γ : ℂ) * I) - (a : ℂ) =
      -((c : ℂ) * exp (-((α : ℂ) * I))) * (1 - (a : ℂ) * ((b : ℂ) * exp ((γ : ℂ) * I)))) :
    c ^ 2 * (1 + a ^ 2 * b ^ 2 - 2 * a * b * Real.cos γ) =
      a ^ 2 + b ^ 2 - 2 * a * b * Real.cos γ := by
  have hn := congrArg normSq h
  rw [neg_mul, normSq_neg, map_mul, map_mul, normSq_ofReal, exp_ofReal_mul_I,
    exp_neg_ofReal_mul_I_eq] at hn
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, add_re, add_im, ofReal_re,
    ofReal_im, I_re, I_im, one_re, one_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
    mul_one, zero_sub] at hn
  have hcs := Real.sin_sq_add_cos_sq α
  have hcs' := Real.sin_sq_add_cos_sq γ
  linear_combination (-1 : ℝ) * hn + b ^ 2 * hcs' -
    c ^ 2 * ((1 - a * b * Real.cos γ) ^ 2 + (a * b * Real.sin γ) ^ 2) * hcs -
    c ^ 2 * a ^ 2 * b ^ 2 * hcs'

theorem lt_oplus_of_placement_sq {a b c k : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1)
    (hb1 : b < 1) (hc : 0 ≤ c) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (key : c ^ 2 * (1 + a ^ 2 * b ^ 2 - 2 * a * b * k) = a ^ 2 + b ^ 2 - 2 * a * b * k) :
    c < oplus a b := by
  have hab0 : 0 < a * b := mul_pos ha hb
  have hab1 : a * b < 1 := by nlinarith
  have h1 : a * b * k ≤ a * b := by nlinarith
  have hpos : 0 < 1 + a ^ 2 * b ^ 2 - 2 * a * b * k := by nlinarith
  have hA : 0 < 1 - a ^ 2 := by nlinarith
  have hB : 0 < 1 - b ^ 2 := by nlinarith
  have e : (a + b) ^ 2 * (1 + a ^ 2 * b ^ 2 - 2 * a * b * k) -
      (a ^ 2 + b ^ 2 - 2 * a * b * k) * (1 + a * b) ^ 2 =
      2 * (a * b) * (1 - a ^ 2) * (1 - b ^ 2) * (1 + k) := by ring
  have hpos2 : 0 < 2 * (a * b) * (1 - a ^ 2) * (1 - b ^ 2) * (1 + k) := by positivity
  have hsq : (c * (1 + a * b)) ^ 2 < (a + b) ^ 2 := by
    have h2 : (c * (1 + a * b)) ^ 2 * (1 + a ^ 2 * b ^ 2 - 2 * a * b * k) <
        (a + b) ^ 2 * (1 + a ^ 2 * b ^ 2 - 2 * a * b * k) := by
      have : (c * (1 + a * b)) ^ 2 * (1 + a ^ 2 * b ^ 2 - 2 * a * b * k) =
          (a ^ 2 + b ^ 2 - 2 * a * b * k) * (1 + a * b) ^ 2 := by
        rw [mul_pow, mul_right_comm, key]
      linarith
    exact lt_of_mul_lt_mul_right h2 hpos.le
  have h3 : 0 ≤ c * (1 + a * b) := by positivity
  have h4 : c * (1 + a * b) < a + b := by nlinarith
  rw [oplus, lt_div_iff₀ (by positivity)]
  exact h4

theorem hasDerivAt_canonForm_line {ρ : ℂ → ℝ} {z N : ℂ} {τ b : ℝ}
    (hρ : HasDerivAt (fun t : ℝ => ρ (z + t * N)) b 0) (hD : 1 - ρ z * τ ≠ 0) :
    HasDerivAt (fun t : ℝ => canonForm τ (ρ (z + t * N)))
      ((1 - τ ^ 2) / (1 - ρ z * τ) ^ 2 * b) 0 := by
  have h0 : ρ (z + ((0 : ℝ) : ℂ) * N) = ρ z := by simp
  have hc : HasDerivAt (canonForm τ) ((1 - τ ^ 2) / (1 - ρ z * τ) ^ 2) (ρ z) := by
    have h := ((hasDerivAt_id' (ρ z)).sub_const τ).div
      (((hasDerivAt_id' (ρ z)).mul_const τ).const_sub 1) hD
    refine h.congr_deriv ?_
    field_simp
    ring
  rw [← h0] at hc
  have := hc.comp (0 : ℝ) hρ
  rw [h0] at this
  exact this

theorem hTan_lt_oplus {α β γ : ℝ} (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β)
    (hβ' : β ≤ Real.pi / 2) (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) :
    hTan α β γ < oplus (hTan α γ β) (hTan β γ α) :=
  lt_oplus_of_placement_sq (hTan_pos hα hα' hγ hγ' hβ hβ' (by linarith))
    (hTan_pos hβ hβ' hγ hγ' hα hα' (by linarith))
    (hTan_lt_one hα hα' hγ hγ' hβ hβ' (by linarith))
    (hTan_lt_one hβ hβ' hγ hγ' hα hα' (by linarith))
    (hTan_pos hα hα' hβ hβ' hγ hγ' hs).le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hγ'⟩)
    (Real.cos_le_one γ)
    (normSq_circle_placement_eq (hTan_placement hα hα' hβ hβ' hγ hγ' hs))

theorem canonForm_zero (τ : ℝ) : canonForm τ 0 = -τ := by
  simp [canonForm]

theorem canonForm_neg {τ ϖ : ℝ} (hτ1 : τ < 1) (hϖ0 : 0 ≤ ϖ) (hϖ : ϖ < τ) :
    canonForm τ ϖ < 0 := by
  have hD : 0 < 1 - ϖ * τ := by nlinarith
  rw [canonForm]
  exact div_neg_of_neg_of_pos (by linarith) hD

theorem canonForm_lt_canonForm {τ x y : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hxy : x < y) (hy : y < 1) : canonForm τ x < canonForm τ y := by
  have hdx : 0 < 1 - x * τ := by nlinarith
  have hdy : 0 < 1 - y * τ := by nlinarith
  rw [canonForm, canonForm, div_lt_div_iff₀ hdx hdy]
  nlinarith [mul_pos (sub_pos.2 hxy) (by nlinarith : (0 : ℝ) < 1 - τ ^ 2)]

theorem strictMonoOn_canonForm {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    StrictMonoOn (canonForm τ) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  rw [Set.mem_Ico] at hx hy
  have hxτ : x * τ < 1 := by
    have := mul_le_of_le_one_right hx.1 hτ1.le
    linarith [hx.2]
  have hyτ : y * τ < 1 := by
    have := mul_le_of_le_one_right hy.1 hτ1.le
    linarith [hy.2]
  have hdx : 0 < 1 - x * τ := by linarith
  have hdy : 0 < 1 - y * τ := by linarith
  rw [canonForm, canonForm, div_lt_div_iff₀ hdx hdy]
  nlinarith [mul_pos (sub_pos.2 hxy) (by nlinarith : (0 : ℝ) < 1 - τ ^ 2)]

theorem abs_canonForm_lt_one {τ ϖ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hϖ0 : 0 ≤ ϖ)
    (hϖ1 : ϖ < 1) : |canonForm τ ϖ| < 1 := by
  have hD : 0 < 1 - ϖ * τ := by nlinarith
  rw [canonForm, abs_lt, lt_div_iff₀ hD, div_lt_one hD]
  constructor <;> nlinarith

theorem hasDerivAt_canonForm {τ ϖ : ℝ} (hD : 1 - ϖ * τ ≠ 0) :
    HasDerivAt (canonForm τ) ((1 - τ ^ 2) / (1 - ϖ * τ) ^ 2) ϖ := by
  have h := ((hasDerivAt_id' ϖ).sub_const τ).div (((hasDerivAt_id' ϖ).mul_const τ).const_sub 1) hD
  refine h.congr_deriv ?_
  field_simp
  ring

theorem contDiffAt_canonForm {τ ϖ : ℝ} (hD : 1 - ϖ * τ ≠ 0) :
    ContDiffAt ℝ ∞ (canonForm τ) ϖ :=
  (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_const.sub (contDiffAt_id.mul
    contDiffAt_const)) hD

theorem le_oplus_left {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) :
    a ≤ oplus a b := by
  rw [oplus, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hb0 (by nlinarith : (0 : ℝ) ≤ 1 - a ^ 2)]

end DifferentialGeometry.Geometry.Hyperbolic
