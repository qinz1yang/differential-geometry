module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff Manifold

theorem HasDerivAt.normSq {γ : ℝ → ℂ} {V : ℂ} {t : ℝ} (hγ : HasDerivAt γ V t) :
    HasDerivAt (fun s => Complex.normSq (γ s))
      (2 * ((γ t).re * V.re + (γ t).im * V.im)) t := by
  have hre : HasDerivAt (fun s => (γ s).re) V.re t := by
    refine (reCLM.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
    simp
  have him : HasDerivAt (fun s => (γ s).im) V.im t := by
    refine (imCLM.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
    simp
  have e : (fun s => Complex.normSq (γ s)) =
      fun s => ((γ s).re) ^ 2 + ((γ s).im) ^ 2 := by
    funext s
    simp [Complex.normSq_apply]
    ring
  rw [e]
  refine (((hre.pow 2).add (him.pow 2))).congr_deriv ?_
  simp
  ring

theorem HasDerivAt.normSq_sub_const {γ : ℝ → ℂ} {V : ℂ} (hγ : HasDerivAt γ V 0) (c : ℂ) :
    HasDerivAt (fun t => Complex.normSq (γ t - c))
      (2 * ((γ 0 - c).re * V.re + (γ 0 - c).im * V.im)) 0 := by
  simpa only using HasDerivAt.normSq (hγ.sub_const c)

theorem HasDerivAt.complex_re {γ : ℝ → ℂ} {V : ℂ} (hγ : HasDerivAt γ V 0) :
    HasDerivAt (fun t => (γ t).re) V.re 0 := by
  refine (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
  simp

theorem HasDerivAt.complex_im {γ : ℝ → ℂ} {V : ℂ} (hγ : HasDerivAt γ V 0) :
    HasDerivAt (fun t => (γ t).im) V.im 0 := by
  refine (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
  simp

namespace DifferentialGeometry.Analysis.Complex

theorem norm_real_smul_circle_sq {r : ℝ} (hr : 0 ≤ r) (w : Circle) :
    ‖r • (w : ℂ)‖ ^ 2 = r ^ 2 := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr]

theorem norm_inv_smul_mul_circle_sq {r : ℝ} (hr : 0 ≤ r) (P : ℂ) (w : Circle) :
    ‖(2 * r)⁻¹ • (P * w)‖ ^ 2 = ‖P‖ ^ 2 / (4 * r ^ 2) := by
  rw [norm_smul, norm_mul, Circle.norm_coe, mul_one, norm_inv,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r)]
  field_simp
  ring

theorem continuousAt_norm_add_re_comp {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun u => ‖f u‖ + (f u).re) z :=
  (continuous_norm.continuousAt.comp hf).add (Complex.continuous_re.continuousAt.comp hf)

theorem norm_add_ofReal_of_im_eq_zero {u : ℂ} (h : u.im = 0) :
    ‖u + 3 / 2‖ = |u.re + 3 / 2| := by
  have e : u + 3 / 2 = ((u.re + 3 / 2 : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
  rw [e, Complex.norm_real, Real.norm_eq_abs]

theorem norm_neg_conj_sub (u : ℂ) : ‖-conj u - 3 / 2‖ = ‖u + 3 / 2‖ := by
  rw [show -conj u - 3 / 2 = -conj (u + 3 / 2) by simp [map_ofNat]; ring, norm_neg,
    Complex.norm_conj]

theorem re_mul_sub_le (c z u : ℂ) : (c * u).re - ‖c‖ * ‖z - u‖ ≤ (c * z).re := by
  have h : (c * z).re = (c * u).re + (c * (z - u)).re := by
    rw [← add_re]
    congr 1
    ring
  have h2 := abs_re_le_norm (c * (z - u))
  rw [norm_mul] at h2
  have h3 := (abs_le.mp h2).1
  linarith only [h, h3]

end DifferentialGeometry.Analysis.Complex

namespace Complex

theorem re_sq_eq (u : ℂ) : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by
  simp only [sq, Complex.mul_re]

theorem sq_of_norm_sub {u : ℂ} {c S : ℝ} (hn : ‖u - c‖ = S) :
    (u.re - c) ^ 2 + u.im ^ 2 = S ^ 2 := by
  rw [← hn, Complex.sq_norm, normSq_apply]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  ring

theorem abs_re_sq_div_normSq_le (u : ℂ) : |(u ^ 2).re / normSq u| ≤ 1 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hs : 0 < normSq u := normSq_pos.mpr hu
  rw [abs_div, abs_of_pos hs, div_le_one hs, re_sq_eq, normSq_apply, abs_le]
  constructor <;> nlinarith [sq_nonneg u.re, sq_nonneg u.im]

theorem contDiffAt_normSq_comp {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun u => normSq (f u)) z := by
  have hr : ContDiffAt ℝ ∞ (fun u => (f u).re) z := reCLM.contDiff.contDiffAt.comp z hf
  have hi : ContDiffAt ℝ ∞ (fun u => (f u).im) z := imCLM.contDiff.contDiffAt.comp z hf
  simp only [normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

theorem normSq_sub_real (z : ℂ) (c : ℝ) :
    Complex.normSq (z - c) = (z.re - c) * (z.re - c) + z.im * z.im := by
  rw [Complex.normSq_apply]
  simp

theorem sq_norm_sub_real (z : ℂ) (c : ℝ) : ‖z - c‖ ^ 2 = (z.re - c) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

theorem normSq_sub_ofReal (w : ℂ) (C : ℝ) :
    Complex.normSq (w - C) = Complex.normSq w - 2 * C * w.re + C ^ 2 := by
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

theorem normSq_ge_of_norm_ge {x : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : r ≤ ‖x‖) :
    r ^ 2 ≤ Complex.normSq x := by
  rw [← Complex.sq_norm]; exact pow_le_pow_left₀ hr h 2

theorem normSq_gt_of_norm_gt {x : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : r < ‖x‖) :
    r ^ 2 < Complex.normSq x := by
  rw [← Complex.sq_norm]; exact pow_lt_pow_left₀ h hr two_ne_zero

theorem three_halves_eq_ofReal : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by
  push_cast
  ring

theorem three_le_norm_sub_add (u : ℂ) : 3 ≤ ‖u - 3 / 2‖ + ‖u + 3 / 2‖ := by
  have h := norm_sub_le (u + 3 / 2) (u - 3 / 2)
  rw [show u + 3 / 2 - (u - 3 / 2) = ((3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h
  linarith

theorem norm_add_re_pos_of_im_ne {w : ℂ} (h : w.im ≠ 0) : 0 < ‖w‖ + w.re := by
  have := Complex.abs_re_lt_norm.2 h
  linarith [neg_abs_le w.re]

theorem cross_I_mul (N : ℂ) : N.re * (I * N).im - (I * N).re * N.im = ‖N‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, normSq_apply]
  simp only [mul_im, mul_re, I_re, I_im]
  ring

theorem norm_lt_of_norm_sub_lt {z : ℂ} {γ : ℝ} (h : ‖z - γ‖ < 1) : ‖z‖ < |γ| + 1 := by
  have h1 := norm_sub_norm_le z (γ : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith

theorem lt_norm_sub_of_norm_sub_lt {z : ℂ} {γ γ' : ℝ} (h : ‖z - γ‖ < 1) :
    |γ - γ'| - 1 < ‖z - γ'‖ := by
  have h1 : ‖((γ - γ' : ℝ) : ℂ)‖ ≤ ‖z - γ'‖ + ‖z - γ‖ := by
    have h2 : ((γ - γ' : ℝ) : ℂ) = (z - γ') - (z - γ) := by push_cast; ring
    rw [h2]
    exact norm_sub_le _ _
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith

theorem ofReal_add_mem_closedBall_iff (x y : ℝ) :
    (x : ℂ) + (y : ℂ) * I ∈ Metric.closedBall (0 : ℂ) 3 ↔ x ^ 2 + y ^ 2 ≤ 9 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h0 := norm_nonneg ((x : ℂ) + (y : ℂ) * I)
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

theorem re_sq_add_im_sq_le_of_mem_closedBall {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 3) :
    z.re ^ 2 + z.im ^ 2 ≤ 9 := by
  have h := (ofReal_add_mem_closedBall_iff z.re z.im).mp (by rwa [Complex.re_add_im])
  exact h

theorem false_of_norm_sub_lt {a b : ℂ} {r s d : ℝ} {z : ℂ} (hz : ‖z - a‖ < r) (hw : ‖z - b‖ < s)
    (hd : d ≤ ‖a - b‖) (hrs : r + s ≤ d) : False := by
  have htri := norm_sub_le_norm_sub_add_norm_sub a z b
  rw [norm_sub_rev a z] at htri
  have hsum : ‖z - a‖ + ‖z - b‖ < d := lt_of_lt_of_le (add_lt_add hz hw) hrs
  exact (not_lt_of_ge hd) (lt_of_le_of_lt htri hsum)

theorem cross_mul_I (N : ℂ) : N.re * (N * I).im - (N * I).re * N.im = ‖N‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, normSq_apply]
  simp only [mul_im, mul_re, I_re, I_im]
  ring

end Complex

namespace DifferentialGeometry.Analysis

theorem mfderiv_norm_sq_ne_zero_of_norm_sq_eq_one (w : ℂ) (hw : ‖w‖ ^ 2 = 1) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z : ℂ => ‖z‖ ^ 2) w ≠ 0 := by
  rw [mfderiv_eq_fderiv, fderiv_norm_sq_apply]
  intro h
  have h1 := DFunLike.congr_fun h w
  change 2 • (innerSL ℝ w) w = 0 at h1
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hw] at h1
  norm_num at h1

end DifferentialGeometry.Analysis

end
