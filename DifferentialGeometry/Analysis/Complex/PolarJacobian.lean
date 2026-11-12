module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Complex

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

def halfArg (S R J : ℝ) : ℝ := 2 * Real.arctan (J / (S + R))

def negHalfArg (S R J : ℝ) : ℝ := Real.pi - 2 * Real.arctan (J / (S - R))

theorem cos_two_arctan (t : ℝ) : Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_arctan]
  have h : 0 < 1 + t ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt h.le]
  field_simp
  ring

theorem sin_two_arctan (t : ℝ) : Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  rw [Real.sin_two_mul, Real.cos_arctan, Real.sin_arctan]
  have h : 0 < 1 + t ^ 2 := by positivity
  have hs := Real.sq_sqrt h.le
  have hs0 : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  field_simp
  rw [hs]

theorem halfArg_cos {S R J : ℝ} (hS : 0 < S) (hSR : 0 < S + R) (h : R ^ 2 + J ^ 2 = S ^ 2) :
    Real.cos (halfArg S R J) = R / S := by
  rw [halfArg, cos_two_arctan]
  have hI : J ^ 2 = (S - R) * (S + R) := by linarith
  field_simp
  linear_combination (-(S + R)) * hI

theorem halfArg_sin {S R J : ℝ} (hS : 0 < S) (hSR : 0 < S + R) (h : R ^ 2 + J ^ 2 = S ^ 2) :
    Real.sin (halfArg S R J) = J / S := by
  rw [halfArg, sin_two_arctan]
  have hI : J ^ 2 = (S - R) * (S + R) := by linarith
  field_simp
  linear_combination (-J) * hI

theorem negHalfArg_cos {S R J : ℝ} (hS : 0 < S) (hSR : 0 < S - R) (h : R ^ 2 + J ^ 2 = S ^ 2) :
    Real.cos (negHalfArg S R J) = R / S := by
  rw [negHalfArg, Real.cos_pi_sub, cos_two_arctan]
  have hI : J ^ 2 = (S - R) * (S + R) := by linarith
  field_simp
  linear_combination (S - R) * hI

theorem negHalfArg_sin {S R J : ℝ} (hS : 0 < S) (hSR : 0 < S - R) (h : R ^ 2 + J ^ 2 = S ^ 2) :
    Real.sin (negHalfArg S R J) = J / S := by
  rw [negHalfArg, Real.sin_pi_sub, sin_two_arctan]
  have hI : J ^ 2 = (S - R) * (S + R) := by linarith
  field_simp
  linear_combination (-J) * hI

theorem polar_of_cos_sin {S R J θ : ℝ} (hS : 0 < S) (hc : Real.cos θ = R / S)
    (hs : Real.sin θ = J / S) : (⟨R, J⟩ : ℂ) = (S : ℂ) * exp ((θ : ℂ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im]
    rw [hc]
    field_simp
    ring
  · simp only [mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im]
    rw [hs]
    field_simp
    ring

theorem negHalfArg_polar {S R J : ℝ} (hS : 0 < S) (hSR : 0 < S - R)
    (h : R ^ 2 + J ^ 2 = S ^ 2) :
    (⟨R, J⟩ : ℂ) = (S : ℂ) * exp ((negHalfArg S R J : ℂ) * I) :=
  polar_of_cos_sin hS (negHalfArg_cos hS hSR h) (negHalfArg_sin hS hSR h)

theorem halfArg_mem (S R J : ℝ) : halfArg S R J ∈ Set.Ioo (-Real.pi) Real.pi := by
  have h1 := Real.neg_pi_div_two_lt_arctan (J / (S + R))
  have h2 := Real.arctan_lt_pi_div_two (J / (S + R))
  constructor <;> unfold halfArg <;> linarith

theorem negHalfArg_mem {S R J : ℝ} : negHalfArg S R J ∈ Set.Ioo 0 (2 * Real.pi) := by
  have h1 := Real.neg_pi_div_two_lt_arctan (J / (S - R))
  have h2 := Real.arctan_lt_pi_div_two (J / (S - R))
  constructor <;> unfold negHalfArg <;> linarith

theorem halfArg_neg (S R J : ℝ) : halfArg S R (-J) = -halfArg S R J := by
  simp [halfArg, neg_div, Real.arctan_neg]

theorem negHalfArg_neg (S R J : ℝ) :
    negHalfArg S R (-J) = 2 * Real.pi - negHalfArg S R J := by
  simp only [negHalfArg, neg_div, Real.arctan_neg]
  ring

theorem halfArg_zero (S R : ℝ) : halfArg S R 0 = 0 := by
  simp [halfArg]

theorem negHalfArg_zero (S R : ℝ) : negHalfArg S R 0 = Real.pi := by
  simp [negHalfArg]

theorem halfArg_pos {S R J : ℝ} (hSR : 0 < S + R) (hI : 0 < J) : 0 < halfArg S R J := by
  have : 0 < Real.arctan (J / (S + R)) := Real.arctan_pos.2 (div_pos hI hSR)
  unfold halfArg
  linarith

theorem negHalfArg_lt_pi {S R J : ℝ} (hSR : 0 < S - R) (hI : 0 < J) :
    negHalfArg S R J < Real.pi := by
  have : 0 < Real.arctan (J / (S - R)) := Real.arctan_pos.2 (div_pos hI hSR)
  unfold negHalfArg
  linarith

theorem hasDerivAt_halfArg {R J : ℝ → ℝ} {S R' I' t : ℝ} (hR : HasDerivAt R R' t)
    (hI : HasDerivAt J I' t) (hSR : 0 < S + R t) :
    HasDerivAt (fun s => halfArg S (R s) (J s))
      (2 * ((S + R t) * I' - J t * R') / ((S + R t) ^ 2 + J t ^ 2)) t := by
  have hd : HasDerivAt (fun s => S + R s) R' t := hR.const_add S
  have h := ((hI.div hd hSR.ne').arctan).const_mul 2
  refine h.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp

theorem hasDerivAt_negHalfArg {R J : ℝ → ℝ} {S R' I' t : ℝ} (hR : HasDerivAt R R' t)
    (hI : HasDerivAt J I' t) (hSR : 0 < S - R t) :
    HasDerivAt (fun s => negHalfArg S (R s) (J s))
      (-(2 * ((S - R t) * I' + J t * R') / ((S - R t) ^ 2 + J t ^ 2))) t := by
  have hd : HasDerivAt (fun s => S - R s) (-R') t := hR.const_sub S
  have h := (((hI.div hd hSR.ne').arctan).const_mul 2).const_sub Real.pi
  refine h.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

theorem halfArg_deriv_off {S R J R' I' : ℝ} (hS : 0 < S) (hSR : 0 < S + R)
    (h : R ^ 2 + J ^ 2 = S ^ 2) (hd : R * R' + J * I' = 0) (hI : J ≠ 0) :
    2 * ((S + R) * I' - J * R') / ((S + R) ^ 2 + J ^ 2) = -R' / J := by
  have hden : (S + R) ^ 2 + J ^ 2 = 2 * S * (S + R) := by nlinarith
  rw [hden, div_eq_div_iff (by positivity) hI]
  linear_combination (2 * (S + R)) * hd - (2 * R') * h

theorem halfArg_deriv_on {S R J R' I' : ℝ} (hS : 0 < S) (hI : J = 0) (hR : R = S) :
    2 * ((S + R) * I' - J * R') / ((S + R) ^ 2 + J ^ 2) = I' / S := by
  subst hI hR
  field_simp
  ring

theorem negHalfArg_deriv_off {S R J R' I' : ℝ} (hS : 0 < S) (hSR : 0 < S - R)
    (h : R ^ 2 + J ^ 2 = S ^ 2) (hd : R * R' + J * I' = 0) (hI : J ≠ 0) :
    -(2 * ((S - R) * I' + J * R') / ((S - R) ^ 2 + J ^ 2)) = -R' / J := by
  have hden : (S - R) ^ 2 + J ^ 2 = 2 * S * (S - R) := by nlinarith
  rw [hden, neg_div J R', neg_inj, div_eq_div_iff (by positivity) hI]
  linear_combination (2 * (S - R)) * hd + (2 * R') * h

theorem negHalfArg_deriv_on {S R J R' I' : ℝ} (hS : 0 < S) (hI : J = 0) (hR : R = -S) :
    -(2 * ((S - R) * I' + J * R') / ((S - R) ^ 2 + J ^ 2)) = -I' / S := by
  subst hI hR
  field_simp
  ring

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem halfArg_polar {S R J : ℝ} (hS : 0 < S) (hSR : 0 < S + R) (h : R ^ 2 + J ^ 2 = S ^ 2) :
    (⟨R, J⟩ : ℂ) = (S : ℂ) * exp ((halfArg S R J : ℂ) * I) :=
  polar_of_cos_sin hS (halfArg_cos hS hSR h) (halfArg_sin hS hSR h)

end DifferentialGeometry.Analysis
