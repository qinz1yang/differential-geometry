module

public import DifferentialGeometry.Geometry.Euclidean.CircleAngle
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

namespace DifferentialGeometry.Analysis.Complex

def negHalfArg (S R J : ℝ) : ℝ := Real.pi - 2 * Real.arctan (J / (S - R))

theorem negHalfArg_cos {S R J : ℝ} (hS : 0 < S) (hSR : 0 < S - R) (h : R ^ 2 + J ^ 2 = S ^ 2) :
    Real.cos (negHalfArg S R J) = R / S := by
  rw [negHalfArg, Real.cos_pi_sub, DifferentialGeometry.Geometry.Euclidean.cos_two_arctan]
  have hI : J ^ 2 = (S - R) * (S + R) := by linarith
  field_simp
  linear_combination (S - R) * hI

theorem negHalfArg_sin {S R J : ℝ} (hS : 0 < S) (hSR : 0 < S - R) (h : R ^ 2 + J ^ 2 = S ^ 2) :
    Real.sin (negHalfArg S R J) = J / S := by
  rw [negHalfArg, Real.sin_pi_sub, DifferentialGeometry.Geometry.Euclidean.sin_two_arctan]
  have hI : J ^ 2 = (S - R) * (S + R) := by linarith
  field_simp
  linear_combination (-J) * hI

theorem negHalfArg_polar {S R J : ℝ} (hS : 0 < S) (hSR : 0 < S - R)
    (h : R ^ 2 + J ^ 2 = S ^ 2) :
    (⟨R, J⟩ : ℂ) = (S : ℂ) * exp ((negHalfArg S R J : ℂ) * I) :=
  DifferentialGeometry.Geometry.Euclidean.polar_of_cos_sin hS (negHalfArg_cos hS hSR h) (negHalfArg_sin hS hSR h)

theorem halfArg_mem (S R J : ℝ) : DifferentialGeometry.Geometry.Euclidean.halfArg S R J ∈ Set.Ioo (-Real.pi) Real.pi := by
  have h1 := Real.neg_pi_div_two_lt_arctan (J / (S + R))
  have h2 := Real.arctan_lt_pi_div_two (J / (S + R))
  constructor <;> unfold DifferentialGeometry.Geometry.Euclidean.halfArg <;> linarith

theorem negHalfArg_mem {S R J : ℝ} : negHalfArg S R J ∈ Set.Ioo 0 (2 * Real.pi) := by
  have h1 := Real.neg_pi_div_two_lt_arctan (J / (S - R))
  have h2 := Real.arctan_lt_pi_div_two (J / (S - R))
  constructor <;> unfold negHalfArg <;> linarith

theorem halfArg_neg (S R J : ℝ) : DifferentialGeometry.Geometry.Euclidean.halfArg S R (-J) = -DifferentialGeometry.Geometry.Euclidean.halfArg S R J := by
  simp [DifferentialGeometry.Geometry.Euclidean.halfArg, neg_div, Real.arctan_neg]

theorem negHalfArg_neg (S R J : ℝ) :
    negHalfArg S R (-J) = 2 * Real.pi - negHalfArg S R J := by
  simp only [negHalfArg, neg_div, Real.arctan_neg]
  ring

theorem halfArg_zero (S R : ℝ) : DifferentialGeometry.Geometry.Euclidean.halfArg S R 0 = 0 := by
  simp [DifferentialGeometry.Geometry.Euclidean.halfArg]

theorem negHalfArg_zero (S R : ℝ) : negHalfArg S R 0 = Real.pi := by
  simp [negHalfArg]

theorem halfArg_pos {S R J : ℝ} (hSR : 0 < S + R) (hI : 0 < J) : 0 < DifferentialGeometry.Geometry.Euclidean.halfArg S R J := by
  have : 0 < Real.arctan (J / (S + R)) := Real.arctan_pos.2 (div_pos hI hSR)
  unfold DifferentialGeometry.Geometry.Euclidean.halfArg
  linarith

theorem negHalfArg_lt_pi {S R J : ℝ} (hSR : 0 < S - R) (hI : 0 < J) :
    negHalfArg S R J < Real.pi := by
  have : 0 < Real.arctan (J / (S - R)) := Real.arctan_pos.2 (div_pos hI hSR)
  unfold negHalfArg
  linarith

theorem hasDerivAt_halfArg {R J : ℝ → ℝ} {S R' I' t : ℝ} (hR : HasDerivAt R R' t)
    (hI : HasDerivAt J I' t) (hSR : 0 < S + R t) :
    HasDerivAt (fun s => DifferentialGeometry.Geometry.Euclidean.halfArg S (R s) (J s))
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

theorem halfArg_neg_re (S R J : ℝ) : DifferentialGeometry.Geometry.Euclidean.halfArg S (-R) J = Real.pi - negHalfArg S R J := by
  unfold DifferentialGeometry.Geometry.Euclidean.halfArg negHalfArg
  rw [← sub_eq_add_neg]
  ring

end DifferentialGeometry.Analysis.Complex

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Geometry.Euclidean

theorem halfArg_mem_Ico {S R J : ℝ} (hJ : 0 ≤ J) (hSR : 0 < S + R) :
    0 ≤ halfArg S R J ∧ halfArg S R J < Real.pi := by
  unfold halfArg
  have h1 : 0 ≤ J / (S + R) := div_nonneg hJ hSR.le
  have h2 := Real.arctan_lt_pi_div_two (J / (S + R))
  have h3 : 0 ≤ Real.arctan (J / (S + R)) := Real.arctan_nonneg.2 h1
  constructor <;> linarith

theorem negHalfArg_mem_Ioc {S R J : ℝ} (hJ : 0 ≤ J) (hSR : 0 < S - R) :
    0 < Analysis.Complex.negHalfArg S R J ∧ Analysis.Complex.negHalfArg S R J ≤ Real.pi := by
  unfold Analysis.Complex.negHalfArg
  have h1 : 0 ≤ J / (S - R) := div_nonneg hJ hSR.le
  have h2 := Real.arctan_lt_pi_div_two (J / (S - R))
  have h3 : 0 ≤ Real.arctan (J / (S - R)) := Real.arctan_nonneg.2 h1
  constructor <;> linarith

theorem halfArg_mem_Icc {S R J : ℝ} (hSR : 0 ≤ S + R) (hJ : 0 ≤ J) :
    0 ≤ halfArg S R J ∧ halfArg S R J ≤ Real.pi := by
  unfold halfArg
  have h1 := Real.arctan_lt_pi_div_two (J / (S + R))
  have h2 : 0 ≤ Real.arctan (J / (S + R)) := Real.arctan_nonneg.2 (div_nonneg hJ hSR)
  constructor <;> linarith

theorem negHalfArg_mem_Icc {S R J : ℝ} (hSR : 0 ≤ S - R) (hJ : 0 ≤ J) :
    0 ≤ Analysis.Complex.negHalfArg S R J ∧ Analysis.Complex.negHalfArg S R J ≤ Real.pi := by
  unfold Analysis.Complex.negHalfArg
  have h1 := Real.arctan_lt_pi_div_two (J / (S - R))
  have h2 : 0 ≤ Real.arctan (J / (S - R)) := Real.arctan_nonneg.2 (div_nonneg hJ hSR)
  constructor <;> linarith

theorem halfArg_mem_Ioo {S R J : ℝ} (hSR : 0 < S + R) (hJ : 0 < J) :
    0 < halfArg S R J ∧ halfArg S R J < Real.pi :=
  ⟨Analysis.Complex.halfArg_pos hSR hJ, (Analysis.Complex.halfArg_mem S R J).2⟩

theorem negHalfArg_mem_Ioo {S R J : ℝ} (hSR : 0 < S - R) (hJ : 0 < J) :
    0 < Analysis.Complex.negHalfArg S R J ∧ Analysis.Complex.negHalfArg S R J < Real.pi :=
  ⟨(Analysis.Complex.negHalfArg_mem (S := S) (R := R) (J := J)).1, Analysis.Complex.negHalfArg_lt_pi hSR hJ⟩

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis.Complex

open DifferentialGeometry.Geometry.Euclidean

theorem halfArg_le_negHalfArg {S R J R' J' : ℝ} (hS : 0 < S) (hSR : 0 < S + R)
    (hSR' : 0 < S - R') (h : R ^ 2 + J ^ 2 = S ^ 2) (h' : R' ^ 2 + J' ^ 2 = S ^ 2)
    (hJ : 0 ≤ J) (hJ' : 0 ≤ J') (hRR : R' ≤ R) : halfArg S R J ≤ negHalfArg S R' J' := by
  obtain ⟨a0, a1⟩ := halfArg_mem_Ico hJ hSR
  obtain ⟨b0, b1⟩ := negHalfArg_mem_Ioc hJ' hSR'
  by_contra hc
  have hlt : negHalfArg S R' J' < halfArg S R J := not_le.1 hc
  have := Real.cos_lt_cos_of_nonneg_of_le_pi b0.le a1.le hlt
  rw [halfArg_cos hS hSR h, negHalfArg_cos hS hSR' h'] at this
  rw [div_lt_div_iff_of_pos_right hS] at this
  linarith

theorem polar_of_norm_sub_negHalfArg {u : ℂ} {c S : ℝ} (hS : 0 < S) (hn : ‖u - c‖ = S)
    (hpos : 0 < S - (u.re - c)) :
    u = (c : ℂ) + (S : ℂ) * exp ((negHalfArg S (u.re - c) u.im : ℂ) * I) := by
  have hsq : (u.re - c) ^ 2 + u.im ^ 2 = S ^ 2 := by
    rw [← hn, Complex.sq_norm, normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    ring
  rw [← negHalfArg_polar hS hpos hsq]
  apply Complex.ext <;> simp

theorem halfArg_lt_negHalfArg_of_re {S R J R' J' : ℝ} (hS : 0 < S) (hR : 0 < R) (hR' : R' < 0)
    (h : R ^ 2 + J ^ 2 = S ^ 2) (h' : R' ^ 2 + J' ^ 2 = S ^ 2) :
    halfArg S R J < negHalfArg S R' J' := by
  have hJ : J ^ 2 ≤ S ^ 2 := by nlinarith [sq_nonneg R]
  have hJ' : J' ^ 2 ≤ S ^ 2 := by nlinarith [sq_nonneg R']
  have hq : J / (S + R) < 1 := by
    rw [div_lt_one (by linarith)]
    nlinarith [sq_nonneg (J - S)]
  have hq' : J' / (S - R') < 1 := by
    rw [div_lt_one (by linarith)]
    nlinarith [sq_nonneg (J' - S)]
  have a1 : Real.arctan (J / (S + R)) < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono hq
  have a2 : Real.arctan (J' / (S - R')) < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono hq'
  unfold halfArg negHalfArg
  linarith

end DifferentialGeometry.Analysis.Complex
