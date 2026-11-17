module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import DifferentialGeometry.Geometry.Hyperbolic.TriangleTrig
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Geometry.Hyperbolic

def oplus (a b : ℝ) : ℝ := (a + b) / (1 + a * b)

def canonForm (τ ϖ : ℝ) : ℝ := (ϖ - τ) / (1 - ϖ * τ)

private theorem normSq_lt_one_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : normSq z < 1 := by
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg z]

private theorem norm_conj_mul_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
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

private theorem one_sub_normSq_mob {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    1 - normSq (diskMoebius a z) = (1 - normSq a) * (1 - normSq z) / normSq (1 - conj a * z) := by
  have hp : normSq (1 - conj a * z) ≠ 0 := normSq_eq_zero.not.2 h
  rw [diskMoebius, map_div₀, eq_div_iff hp, sub_mul, div_mul_cancel₀ _ hp, one_mul,
    ← Complex.normSq_diskMoebius_identity]

private theorem normSq_mob_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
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
  have h := normSq_mob_lt_one ha hz
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg (diskMoebius a z)]

private theorem normSq_mob_eq (p W : ℂ) :
    normSq (diskMoebius p W) = normSq (W - p) / normSq (1 - conj p * W) := by
  rw [diskMoebius, map_div₀]

theorem normSq_one_sub_ofReal_mul (t : ℝ) (W : ℂ) :
    normSq (1 - (t : ℂ) * W) = (1 - t * W.re) ^ 2 + t ^ 2 * W.im ^ 2 := by
  rw [normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
    sub_zero, zero_sub]
  ring

private theorem norm_mob_ofReal_sq {t : ℝ} {W : ℂ} (h : 1 - (t : ℂ) * W ≠ 0) :
    ‖diskMoebius (t : ℂ) W‖ ^ 2 * ((1 - t * W.re) ^ 2 + t ^ 2 * W.im ^ 2) =
      (W.re - t) ^ 2 + W.im ^ 2 := by
  have hN : normSq (1 - (t : ℂ) * W) ≠ 0 := normSq_eq_zero.not.2 h
  rw [Complex.sq_norm, normSq_mob_eq, Complex.conj_ofReal, ← normSq_one_sub_ofReal_mul,
    div_mul_cancel₀ _ hN, normSq_apply]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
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

private theorem bracketCof_pos {t X Y r m : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hX : X < 1)
    (hm1 : m < 1) (hN : 0 < (1 - t * X) ^ 2 + t ^ 2 * Y ^ 2) (h1 : 0 < r + X)
    (h2 : 0 < m * (1 - t * X) + t - X) : 0 < bracketCof t X Y r m := by
  unfold bracketCof
  have a1 : 0 < 1 - t * m := by nlinarith
  have a2 : 0 < 1 - t ^ 2 := by nlinarith
  have a3 : 0 < 1 - 2 * t * X + t ^ 2 := by nlinarith
  positivity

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
  have hm := norm_mob_ofReal_sq hne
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

end DifferentialGeometry.Geometry.Hyperbolic
