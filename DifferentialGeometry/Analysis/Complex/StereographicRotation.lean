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

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Complex

def sphMoeb (a z : ℂ) : ℂ := (z - a) / (1 + conj a * z)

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

private theorem sq_norm_sub_sph (a b : ℂ) :
    ‖b - a‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (conj a * b).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem sq_norm_one_add_sph (a b : ℂ) :
    ‖1 + conj a * b‖ ^ 2 = 1 + ‖a‖ ^ 2 * ‖b‖ ^ 2 + 2 * (conj a * b).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add,
    Complex.normSq_one, Complex.normSq_mul, Complex.normSq_conj]
  simp only [one_mul]
  rw [Complex.conj_re]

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

theorem norm_sphMoeb_eq_sqrt (b w : ℂ) : ‖sphMoeb b w‖ =
    Real.sqrt ((‖b‖ ^ 2 + ‖w‖ ^ 2 - 2 * (conj b * w).re) /
      (1 + ‖b‖ ^ 2 * ‖w‖ ^ 2 + 2 * (conj b * w).re)) := by
  rw [sphMoeb, norm_div, ← sq_norm_sub_sph, ← sq_norm_one_add_sph, ← div_pow,
    Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]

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
  have hD : B + 2 * X = ‖1 + conj b * ζ‖ ^ 2 := by rw [sq_norm_one_add_sph]
  have hN : A - 2 * X = ‖ζ - b‖ ^ 2 := by rw [sq_norm_sub_sph]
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

end Complex
