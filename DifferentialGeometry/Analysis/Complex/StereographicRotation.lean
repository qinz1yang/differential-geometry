module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import DifferentialGeometry.Analysis.Complex.Circle

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Complex

def sphMoeb (a z : ℂ) : ℂ := (z - a) / (1 + conj a * z)

theorem sphMoeb_self (a : ℂ) : sphMoeb a a = 0 := by
  simp [sphMoeb]

theorem norm_sphMoeb_ofReal_conj (t : ℝ) (ζ : ℂ) :
    ‖sphMoeb t (conj ζ)‖ = ‖sphMoeb t ζ‖ := by
  rw [← Complex.norm_conj (sphMoeb t ζ)]
  congr 1
  simp [sphMoeb, map_div₀]

theorem one_add_conj_mul_self_ne_sph (a : ℂ) : 1 + conj a * a ≠ 0 := by
  rw [← Complex.normSq_eq_conj_mul_self]
  have := Complex.normSq_nonneg a
  intro h
  have h' := congrArg Complex.re h
  simp only [add_re, one_re, ofReal_re, zero_re] at h'
  linarith

theorem one_add_mul_conj_ne_sph {a b : ℂ} (h : 1 + conj a * b ≠ 0) : 1 + a * conj b ≠ 0 := by
  intro h'
  apply h
  have := congrArg conj h'
  simpa [mul_comm] using this

theorem one_add_conj_sphMoeb_mul {a b z : ℂ} (h1 : 1 + conj a * z ≠ 0)
    (h2 : 1 + conj a * b ≠ 0) :
    1 + conj (sphMoeb a b) * sphMoeb a z =
      (1 + conj a * a) * (1 + conj b * z) / ((1 + a * conj b) * (1 + conj a * z)) := by
  have h2' := one_add_mul_conj_ne_sph h2
  unfold sphMoeb
  rw [map_div₀, map_sub, map_add, map_one, map_mul, Complex.conj_conj, div_mul_div_comm,
    add_div' _ _ _ (mul_ne_zero h2' h1)]
  congr 1
  ring

theorem sphMoeb_comp {a b z : ℂ} (h1 : 1 + conj a * z ≠ 0) (h2 : 1 + conj a * b ≠ 0)
    (h3 : 1 + conj b * z ≠ 0) :
    sphMoeb (sphMoeb a b) (sphMoeb a z) = sphMoeb b z * ((1 + a * conj b) / (1 + conj a * b)) := by
  have h2' := one_add_mul_conj_ne_sph h2
  have ha := one_add_conj_mul_self_ne_sph a
  have hd := one_add_conj_sphMoeb_mul h1 h2
  have n : sphMoeb a z - sphMoeb a b =
      (1 + conj a * a) * (z - b) / ((1 + conj a * z) * (1 + conj a * b)) := by
    unfold sphMoeb
    rw [div_sub_div _ _ h1 h2]
    congr 1
    ring
  rw [sphMoeb, hd, n, div_div_div_eq, sphMoeb, div_mul_div_comm]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero ha h3))
    (mul_ne_zero h3 h2)]
  ring

theorem re_conj_mul (a b : ℂ) : (conj a * b).re = a.re * b.re + a.im * b.im := by
  simp only [mul_re, conj_re, conj_im]
  ring

theorem sq_norm_sub_eq_add_sub_two_re_conj_mul (a b : ℂ) :
    ‖b - a‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (conj a * b).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem sq_norm_one_add_conj_mul (a b : ℂ) :
    ‖1 + conj a * b‖ ^ 2 = 1 + ‖a‖ ^ 2 * ‖b‖ ^ 2 + 2 * (conj a * b).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add,
    Complex.normSq_one, Complex.normSq_mul, Complex.normSq_conj]
  simp only [one_mul]
  rw [Complex.conj_re]

theorem norm_one_add_conj_mul_pos {a b : ℂ} (hab : ‖a‖ * ‖b‖ < 1)
    (hc : -(‖a‖ * ‖b‖) < (conj a * b).re) : 0 < ‖1 + conj a * b‖ := by
  have h2 := sq_norm_one_add_conj_mul a b
  have hsq : 0 < ‖1 + conj a * b‖ ^ 2 := by
    rw [h2]
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  by_contra h
  push Not at h
  have := le_antisymm h (norm_nonneg _)
  rw [this] at hsq
  norm_num at hsq

theorem norm_sphMoeb_lt_add_div_one_sub_mul {a b : ℂ} (hab : ‖a‖ * ‖b‖ < 1)
    (hc : -(‖a‖ * ‖b‖) < (conj a * b).re) :
    ‖sphMoeb a b‖ < (‖a‖ + ‖b‖) / (1 - ‖a‖ * ‖b‖) := by
  have hD := norm_one_add_conj_mul_pos hab hc
  have h1 := sq_norm_sub_eq_add_sub_two_re_conj_mul a b
  have h2 := sq_norm_one_add_conj_mul a b
  rw [sphMoeb, norm_div, div_lt_div_iff₀ hD (by linarith)]
  have hl : 0 ≤ ‖b - a‖ * (1 - ‖a‖ * ‖b‖) := mul_nonneg (norm_nonneg _) (by linarith)
  have hr : 0 ≤ (‖a‖ + ‖b‖) * ‖1 + conj a * b‖ :=
    mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  refine (pow_lt_pow_iff_left₀ hl hr two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, h1, h2]
  set A := ‖a‖
  set B := ‖b‖
  set c := (conj a * b).re
  have key : (A + B) ^ 2 * (1 + A ^ 2 * B ^ 2 + 2 * c) -
      (A ^ 2 + B ^ 2 - 2 * c) * (1 - A * B) ^ 2 =
      2 * ((A + B) ^ 2 + (1 - A * B) ^ 2) * (c + A * B) := by ring
  have hpos : 0 < 2 * ((A + B) ^ 2 + (1 - A * B) ^ 2) * (c + A * B) := by
    have : 0 < (1 - A * B) ^ 2 := by nlinarith
    have : 0 < c + A * B := by linarith
    positivity
  linarith

theorem sph_canon_add_eq {ϖ μ τ₁ τ₂ t : ℝ} (ht : τ₁ + τ₂ = t * (1 - τ₁ * τ₂))
    (h1 : 1 + ϖ * τ₁ ≠ 0) (h2 : 1 + μ * τ₂ ≠ 0) :
    (ϖ - τ₁) / (1 + ϖ * τ₁) + (μ - τ₂) / (1 + μ * τ₂) =
      (1 - τ₁ * τ₂) * (ϖ + μ - t * (1 - ϖ * μ)) / ((1 + ϖ * τ₁) * (1 + μ * τ₂)) := by
  rw [div_add_div _ _ h1 h2]
  congr 1
  linear_combination (-(1 - ϖ * μ)) * ht

theorem norm_add_norm_sphMoeb_ofReal_eq {t : ℝ} {ζ : ℂ} (ht : 0 < t) (hY : ζ.im = 0)
    (hX0 : 0 ≤ ζ.re) (hXt : ζ.re ≤ t) :
    ‖ζ‖ + ‖sphMoeb t ζ‖ - t * (1 - ‖ζ‖ * ‖sphMoeb t ζ‖) = 0 := by
  have hζ : ζ = (ζ.re : ℂ) := by
    apply Complex.ext <;> simp [hY]
  set X := ζ.re
  have h1 : 0 < 1 + t * X := by positivity
  have hn : ‖ζ‖ = X := by rw [hζ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX0]
  have hm : ‖sphMoeb t ζ‖ = (t - X) / (1 + t * X) := by
    rw [hζ, sphMoeb, Complex.conj_ofReal]
    have e : ((X : ℂ) - t) / (1 + t * X) = (((X - t) / (1 + t * X) : ℝ) : ℂ) := by push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) h1.le)]
    ring
  rw [hn, hm]
  field_simp
  ring

private theorem norm_mul_exp_I_sph (ζ : ℂ) (t : ℝ) : ‖ζ * exp ((t : ℂ) * I)‖ = ‖ζ‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem hasDerivAt_re_conj_mul_exp (p W : ℂ) :
    HasDerivAt (fun t : ℝ => (conj p * (W * exp ((t : ℂ) * I))).re) (-(conj p * W).im) 0 := by
  have h : HasDerivAt (fun t : ℝ => conj p * (W * exp ((t : ℂ) * I))) (conj p * W * I) 0 := by
    have he : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * I)) I 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I 0 := by
        simpa using h1.mul_const I
      simpa using h2.cexp
    have h3 := (he.const_mul W).const_mul (conj p)
    simpa [mul_assoc] using h3
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  refine hre.congr_deriv ?_
  simp [mul_re, I_re, I_im]

theorem sphMoeb_conj (c w : ℂ) : sphMoeb (conj c) (conj w) = conj (sphMoeb c w) := by
  simp [sphMoeb, map_div₀]

theorem norm_sphMoeb_eq_sqrt (b w : ℂ) : ‖sphMoeb b w‖ =
    Real.sqrt ((‖b‖ ^ 2 + ‖w‖ ^ 2 - 2 * (conj b * w).re) /
      (1 + ‖b‖ ^ 2 * ‖w‖ ^ 2 + 2 * (conj b * w).re)) := by
  rw [sphMoeb, norm_div, ← sq_norm_sub_eq_add_sub_two_re_conj_mul, ← sq_norm_one_add_conj_mul,
    ← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]

theorem one_sub_conj_mul_sphMoeb {a z : ℂ} (h : 1 + conj a * z ≠ 0) :
    1 - conj a * sphMoeb a z = (1 + conj a * a) / (1 + conj a * z) := by
  unfold sphMoeb
  rw [mul_div_assoc', sub_div' h]
  ring_nf

theorem one_sub_conj_mul_sphMoeb_ne {a z : ℂ} (h : 1 + conj a * z ≠ 0) :
    1 - conj a * sphMoeb a z ≠ 0 := by
  have h' : 1 - conj a * sphMoeb a z = (1 + conj a * a) / (1 + conj a * z) := by
    unfold sphMoeb
    rw [mul_div_assoc', sub_div' h]
    ring
  rw [h']
  exact div_ne_zero (one_add_conj_mul_self_ne_sph a) h

theorem hasDerivAt_sphMoeb {a z : ℂ} (h : 1 + conj a * z ≠ 0) :
    HasDerivAt (sphMoeb a) ((1 + conj a * a) / (1 + conj a * z) ^ 2) z := by
  have h1 : HasDerivAt (fun u : ℂ => u - a) 1 z := (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun u : ℂ => 1 + conj a * u) (conj a) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj a)).const_add 1
  refine (h1.div h2 h).congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_sphMoeb_line {a z N : ℂ} (h : 1 + conj a * z ≠ 0) :
    HasDerivAt (fun t : ℝ => sphMoeb a (z + t * N))
      ((1 + conj a * a) / (1 + conj a * z) ^ 2 * N) 0 := by
  have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ) * N) N 0 := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const N).const_add z)
  have hm : HasDerivAt (sphMoeb a) ((1 + conj a * a) / (1 + conj a * z) ^ 2) z :=
    hasDerivAt_sphMoeb h
  have hm' : HasDerivAt (sphMoeb a) ((1 + conj a * a) / (1 + conj a * z) ^ 2)
      (z + ((0 : ℝ) : ℂ) * N) := by
    simpa using hm
  exact hm'.comp (0 : ℝ) hl

theorem hasDerivAt_norm_sphMoeb_rot {b ζ : ℂ} (h1 : 1 + conj b * ζ ≠ 0)
    (h0 : sphMoeb b ζ ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖sphMoeb b (ζ * exp ((t : ℂ) * I))‖)
      ((conj b * ζ).im * (1 + ‖ζ‖ ^ 2) * (1 + ‖b‖ ^ 2) /
        (‖1 + conj b * ζ‖ ^ 4 * ‖sphMoeb b ζ‖)) 0 := by
  set X := (conj b * ζ).re with hX
  set Y := (conj b * ζ).im with hY
  set A := ‖b‖ ^ 2 + ‖ζ‖ ^ 2 with hA
  set B := 1 + ‖b‖ ^ 2 * ‖ζ‖ ^ 2 with hB
  have hc := hasDerivAt_re_conj_mul_exp b ζ
  have e : (fun t : ℝ => ‖sphMoeb b (ζ * exp ((t : ℂ) * I))‖) = fun t : ℝ =>
      Real.sqrt ((A - 2 * (conj b * (ζ * exp ((t : ℂ) * I))).re) /
        (B + 2 * (conj b * (ζ * exp ((t : ℂ) * I))).re)) := by
    funext t
    rw [norm_sphMoeb_eq_sqrt, norm_mul_exp_I_sph]
  have hD : B + 2 * X = ‖1 + conj b * ζ‖ ^ 2 := by rw [sq_norm_one_add_conj_mul]
  have hN : A - 2 * X = ‖ζ - b‖ ^ 2 := by rw [sq_norm_sub_eq_add_sub_two_re_conj_mul]
  have hDpos : 0 < ‖1 + conj b * ζ‖ := norm_pos_iff.2 h1
  have hr : ‖sphMoeb b ζ‖ = ‖ζ - b‖ / ‖1 + conj b * ζ‖ := by rw [sphMoeb, norm_div]
  have hpos : 0 < ‖sphMoeb b ζ‖ := norm_pos_iff.2 h0
  have hζb : 0 < ‖ζ - b‖ := by
    rw [hr] at hpos
    exact (div_pos_iff_of_pos_right hDpos).1 hpos
  have h0' : (A - 2 * (conj b * (ζ * exp (((0 : ℝ) : ℂ) * I))).re) /
      (B + 2 * (conj b * (ζ * exp (((0 : ℝ) : ℂ) * I))).re) ≠ 0 := by
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [← hX, hD, hN]
    positivity
  have hden : B + 2 * (conj b * (ζ * exp (((0 : ℝ) : ℂ) * I))).re ≠ 0 := by
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [← hX, hD]
    positivity
  rw [e]
  refine (((hasDerivAt_const (0 : ℝ) A).sub (hc.const_mul 2)).div
    ((hasDerivAt_const (0 : ℝ) B).add (hc.const_mul 2)) hden |>.sqrt h0').congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one]
  rw [← hX, ← hY, hD, hN]
  have hsq : Real.sqrt (‖ζ - b‖ ^ 2 / ‖1 + conj b * ζ‖ ^ 2) = ‖ζ - b‖ / ‖1 + conj b * ζ‖ := by
    rw [← div_pow, Real.sqrt_sq (by positivity)]
  rw [hsq, hr]
  have hAB : A + B = (1 + ‖ζ‖ ^ 2) * (1 + ‖b‖ ^ 2) := by rw [hA, hB]; ring
  have hND : (A - 2 * X) + (B + 2 * X) = A + B := by ring
  rw [hD, hN] at hND
  field_simp
  linear_combination (2 * Y) * (hND.trans hAB)

theorem exists_norm_sub_lt_of_norm_sphMoeb_lt {a : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℂ, 1 + conj a * z ≠ 0 → ‖sphMoeb a z‖ < δ → ‖z - a‖ < ε := by
  refine ⟨min (1 / (2 * (1 + ‖a‖))) (ε / (2 * (1 + ‖a‖ ^ 2))),
    lt_min (by positivity) (by positivity), fun z hz hq => ?_⟩
  have hm0 : 0 ≤ ‖sphMoeb a z‖ := norm_nonneg _
  have hr0 : 0 ≤ ‖z - a‖ := norm_nonneg _
  have hma : ‖sphMoeb a z‖ * (2 * (1 + ‖a‖)) < 1 :=
    (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le hq (min_le_left _ _))
  have hmc : ‖sphMoeb a z‖ * (2 * (1 + ‖a‖ ^ 2)) < ε :=
    (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le hq (min_le_right _ _))
  have hmA : ‖sphMoeb a z‖ * ‖a‖ ≤ 1 / 2 := by nlinarith [norm_nonneg a]
  have hkey : z - a = sphMoeb a z * (1 + conj a * z) := (div_mul_cancel₀ (z - a) hz).symm
  have h1 : ‖1 + conj a * a‖ ≤ 1 + ‖a‖ ^ 2 :=
    calc ‖1 + conj a * a‖ ≤ ‖(1 : ℂ)‖ + ‖conj a * a‖ := norm_add_le _ _
      _ = 1 + ‖a‖ ^ 2 := by rw [norm_one, norm_mul, Complex.norm_conj, sq]
  have h2 : ‖conj a * (z - a)‖ = ‖a‖ * ‖z - a‖ := by rw [norm_mul, Complex.norm_conj]
  have h3 : ‖1 + conj a * z‖ ≤ 1 + ‖a‖ ^ 2 + ‖a‖ * ‖z - a‖ :=
    calc ‖1 + conj a * z‖ = ‖1 + conj a * a + conj a * (z - a)‖ := by congr 1; ring
      _ ≤ ‖1 + conj a * a‖ + ‖conj a * (z - a)‖ := norm_add_le _ _
      _ ≤ 1 + ‖a‖ ^ 2 + ‖a‖ * ‖z - a‖ := by rw [h2]; linarith [h1]
  have hr : ‖z - a‖ ≤ ‖sphMoeb a z‖ * (1 + ‖a‖ ^ 2 + ‖a‖ * ‖z - a‖) :=
    calc ‖z - a‖ = ‖sphMoeb a z * (1 + conj a * z)‖ := by rw [← hkey]
      _ = ‖sphMoeb a z‖ * ‖1 + conj a * z‖ := norm_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hm0
  nlinarith [mul_le_mul_of_nonneg_right hmA hr0]

theorem normSq_one_add_ofReal_mul (t : ℝ) (ζ : ℂ) :
    Complex.normSq (1 + t * ζ) = (1 + t * ζ.re) ^ 2 + t ^ 2 * ζ.im ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
    sub_zero, add_zero, zero_add]
  ring

theorem sq_norm_sphMoeb_ofReal (t : ℝ) (ζ : ℂ) (h : 0 < 1 + t * ζ.re) :
    ‖sphMoeb t ζ‖ ^ 2 * ((1 + t * ζ.re) ^ 2 + t ^ 2 * ζ.im ^ 2) =
      (ζ.re - t) ^ 2 + ζ.im ^ 2 := by
  have hD : 0 < (1 + t * ζ.re) ^ 2 + t ^ 2 * ζ.im ^ 2 := by positivity
  rw [sphMoeb, Complex.conj_ofReal, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
    normSq_one_add_ofReal_mul, div_mul_cancel₀ _ hD.ne', Complex.normSq_apply]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  ring

theorem sphMoeb_ofReal (t x : ℝ) : sphMoeb t x = (((x - t) / (1 + t * x) : ℝ) : ℂ) := by
  rw [sphMoeb, Complex.conj_ofReal]
  push_cast
  ring

theorem eq_of_norm_eq_of_norm_sphMoeb_ofReal_eq {t : ℝ} (ht : 0 < t) {ζ ξ : ℂ}
    (h1 : 0 < 1 + t * ζ.re) (h2 : 0 < 1 + t * ξ.re) (hn : ‖ξ‖ = ‖ζ‖)
    (hm : ‖sphMoeb t ξ‖ = ‖sphMoeb t ζ‖) (hy : 0 ≤ ζ.im) (hy' : 0 ≤ ξ.im) : ξ = ζ := by
  have e1 := sq_norm_sphMoeb_ofReal t ζ h1
  have e2 := sq_norm_sphMoeb_ofReal t ξ h2
  rw [hm] at e2
  have sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have q1 := sq ζ
  have q2 := sq ξ
  rw [hn] at q2
  have key : (ξ.re - ζ.re) * (2 * t * (‖sphMoeb t ζ‖ ^ 2 + 1)) = 0 := by
    linear_combination e2 - e1 + (1 - ‖sphMoeb t ζ‖ ^ 2 * t ^ 2) * (q1 - q2)
  have hpos : 0 < 2 * t * (‖sphMoeb t ζ‖ ^ 2 + 1) := by positivity
  have hX : ξ.re = ζ.re := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · linarith
  have hY : ξ.im = ζ.im := by
    have hsq : ξ.im ^ 2 = ζ.im ^ 2 := by
      rw [hX] at q2
      linarith
    exact (pow_left_inj₀ hy' hy two_ne_zero).1 hsq
  exact Complex.ext hX hY

theorem norm_sphMoeb_comp {a b z : ℂ} (h1 : 1 + conj a * z ≠ 0) (h2 : 1 + conj a * b ≠ 0)
    (h3 : 1 + conj b * z ≠ 0) :
    ‖sphMoeb (sphMoeb a b) (sphMoeb a z)‖ = ‖sphMoeb b z‖ := by
  rw [Complex.sphMoeb_comp h1 h2 h3, norm_mul]
  have e : conj (a * conj b) = conj a * b := by simp
  rw [← e, DifferentialGeometry.Analysis.Complex.norm_one_add_div_one_add_conj (by rw [e]; exact h2), mul_one]

theorem sphMoeb_unit_mul {u : ℂ} (hu : conj u * u = 1) (c w : ℂ) :
    sphMoeb (u * c) (u * w) = u * sphMoeb c w := by
  unfold sphMoeb
  rw [map_mul]
  have e : 1 + conj u * conj c * (u * w) = 1 + conj c * w := by
    linear_combination (conj c * w) * hu
  rw [e]
  ring

theorem norm_sphMoeb_unit_mul {u : ℂ} (hu : conj u * u = 1) (c w : ℂ) :
    ‖sphMoeb (u * c) (u * w)‖ = ‖sphMoeb c w‖ := by
  rw [sphMoeb_unit_mul hu, norm_mul, Complex.norm_eq_one_of_conj_mul_self hu, one_mul]

theorem norm_sphMoeb_le_one {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hre : 0 ≤ (conj a * z).re) : ‖sphMoeb a z‖ ≤ 1 := by
  have hd : 0 < (1 + conj a * z).re := by
    simp only [add_re, one_re]
    linarith
  have hne : 1 + conj a * z ≠ 0 := by
    intro h
    rw [h, zero_re] at hd
    exact lt_irrefl _ hd
  rw [sphMoeb, norm_div, div_le_one (norm_pos_iff.2 hne)]
  have key : ‖z - a‖ ^ 2 ≤ ‖1 + conj a * z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have h1 : (z - a).re = z.re - a.re := sub_re z a
    have h2 : (z - a).im = z.im - a.im := sub_im z a
    have h3 : (1 + conj a * z).re = 1 + (a.re * z.re + a.im * z.im) := by
      simp [mul_re]
    have h4 : (1 + conj a * z).im = a.re * z.im - a.im * z.re := by
      simp [mul_im]
      ring
    have h5 : (conj a * z).re = a.re * z.re + a.im * z.im := by
      simp [mul_re]
    rw [h1, h2, h3, h4]
    rw [h5] at hre
    have ha' : a.re ^ 2 + a.im ^ 2 ≤ 1 := by
      have hsq := Complex.sq_norm a
      rw [Complex.normSq_apply] at hsq
      nlinarith [norm_nonneg a]
    have hz' : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have hsq := Complex.sq_norm z
      rw [Complex.normSq_apply] at hsq
      nlinarith [norm_nonneg z]
    nlinarith [mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hz')]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key

theorem sphMoeb_zero (w : ℂ) : sphMoeb 0 w = w := by
  simp [sphMoeb]

theorem re_sphMoeb_ofReal_mul (s : ℝ) {w : ℂ} (h0 : 1 + (s : ℂ) * w ≠ 0) :
    (sphMoeb s w).re * Complex.normSq (1 + s * w) = w.re + s * ‖w‖ ^ 2 - s - s ^ 2 * w.re := by
  rw [sphMoeb, Complex.conj_ofReal]
  have hN : Complex.normSq (1 + (s : ℂ) * w) ≠ 0 := (Complex.normSq_pos.2 h0).ne'
  rw [Complex.div_re, add_mul, div_mul_cancel₀ _ hN, div_mul_cancel₀ _ hN,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re,
    one_im]
  ring

theorem im_neg_exp_mul_sphMoeb_ofReal (θ t : ℝ) {ζ : ℂ} (h : 1 + (t : ℂ) * ζ ≠ 0) :
    (-(exp ((θ : ℂ) * I) * sphMoeb t ζ)).im * Complex.normSq (1 + t * ζ) =
      Real.sin θ * t * (1 - ‖ζ‖ ^ 2) - Real.sin θ * (1 - t ^ 2) * ζ.re -
        Real.cos θ * (1 + t ^ 2) * ζ.im := by
  have e1 : (sphMoeb t ζ).im * Complex.normSq (1 + t * ζ) = (1 + t ^ 2) * ζ.im := by
    rw [sphMoeb, Complex.conj_ofReal]
    by_cases hz : 1 + (t : ℂ) * ζ = 0
    · rw [hz]
      have hζ : ζ.im = 0 := by
        have := congrArg Complex.im hz
        simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
          zero_im, zero_add] at this
        rcases mul_eq_zero.1 this with h' | h'
        · rw [h'] at hz
          simp at hz
        · exact h'
      simp [hζ]
    · have hN : Complex.normSq (1 + (t : ℂ) * ζ) ≠ 0 := (Complex.normSq_pos.2 hz).ne'
      rw [Complex.div_im, sub_mul, div_mul_cancel₀ _ hN, div_mul_cancel₀ _ hN]
      simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re,
        one_im]
      ring
  have e2 := re_sphMoeb_ofReal_mul t h
  rw [neg_im, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (-Real.cos θ) * e1 - Real.sin θ * e2


theorem im_sphMoeb_ofReal_mul (s : ℝ) (w : ℂ) : (sphMoeb s w).im * Complex.normSq (1 + s * w) =
    (1 + s ^ 2) * w.im := by
  rw [sphMoeb, Complex.conj_ofReal]
  by_cases h0 : 1 + (s : ℂ) * w = 0
  · rw [h0]
    have hw : w.im = 0 := by
      have := congrArg Complex.im h0
      simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        zero_im, zero_add] at this
      rcases mul_eq_zero.1 this with h | h
      · rw [h] at h0
        simp at h0
      · exact h
    simp [hw]
  · have hN : Complex.normSq (1 + (s : ℂ) * w) ≠ 0 := (Complex.normSq_pos.2 h0).ne'
    rw [Complex.div_im, sub_mul, div_mul_cancel₀ _ hN, div_mul_cancel₀ _ hN]
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re,
      one_im]
    ring
end Complex
