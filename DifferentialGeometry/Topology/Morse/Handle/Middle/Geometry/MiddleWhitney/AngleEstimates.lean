module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Def

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

theorem whitneyAngle_spec :
    ContDiffOn ℝ ∞ whitneyAngle {y | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} ∧
    (∀ y : Fin 2 → ℝ, whitneyAngle ![-y 0, y 1] = Real.pi - whitneyAngle y) ∧
    (∀ y : Fin 2 → ℝ, 0 < y 0 → whitneyAngle y = Real.arctan (y 1 / y 0)) ∧
    (∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      whitneyAngle y ∈ Ioo (-(Real.pi / 2)) (3 * Real.pi / 2) ∧
      y 0 = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) * Real.cos (whitneyAngle y) ∧
      y 1 = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) * Real.sin (whitneyAngle y)) ∧
    InjOn (fun y : Fin 2 → ℝ => ![whitneyAngle y, Real.sqrt (y 0 ^ 2 + y 1 ^ 2)])
      {y | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} ∧
    ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      Function.Injective (fderiv ℝ (fun y' : Fin 2 → ℝ =>
        ![whitneyAngle y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]) y) ∧
      fderiv ℝ whitneyAngle y y = 0 ∧
      fderiv ℝ whitneyAngle y (Pi.single 1 1) = y 0 / (y 0 ^ 2 + y 1 ^ 2) := by
  have hΩr : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      0 < y 0 ^ 2 + y 1 ^ 2 := by
    intro y hy
    by_contra hle
    push Not at hle
    have h0 : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = 0 := Real.sqrt_eq_zero'.mpr hle
    have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    rw [h0, h1] at hy
    norm_num at hy
  have hsq : ∀ y : Fin 2 → ℝ, Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := fun y =>
    Real.sq_sqrt (by positivity)
  have hCDA : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      ContDiffAt ℝ ∞ whitneyAngle y := by
    intro y hy
    have h0 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 0) := contDiff_apply ℝ ℝ 0
    have h1 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 1) := contDiff_apply ℝ ℝ 1
    have hs : ContDiffAt ℝ ∞ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) y :=
      ((h0.pow 2).add (h1.pow 2)).contDiffAt.sqrt (hΩr y hy).ne'
    have hq : ContDiffAt ℝ ∞
        (fun y : Fin 2 → ℝ => y 0 / (Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1)) y :=
      h0.contDiffAt.div (hs.add h1.contDiffAt) hy.ne'
    exact contDiffAt_const.sub (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp y hq))
  have hpolar : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      whitneyAngle y ∈ Ioo (-(Real.pi / 2)) (3 * Real.pi / 2) ∧
      y 0 = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) * Real.cos (whitneyAngle y) ∧
      y 1 = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) * Real.sin (whitneyAngle y) := by
    intro y hy
    have hr2 : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := hsq y
    have hrpos : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := Real.sqrt_pos.mpr (hΩr y hy)
    set r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hr_def
    set q := y 0 / (r + y 1) with hq_def
    have hθ : whitneyAngle y = Real.pi / 2 - 2 * Real.arctan q := rfl
    have hs1 : 0 < Real.sqrt (1 + q ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : Real.sqrt (1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
    have hkey : (r + y 1) ^ 2 + y 0 ^ 2 = 2 * r * (r + y 1) := by nlinarith
    have h1q : 1 + q ^ 2 = 2 * r / (r + y 1) := by
      rw [hq_def, div_pow]
      field_simp
      linarith [hkey]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hθ]; linarith [Real.arctan_lt_pi_div_two q]
    · rw [hθ]; linarith [Real.neg_pi_div_two_lt_arctan q]
    · rw [hθ, Real.cos_pi_div_two_sub, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have : 2 * (q / Real.sqrt (1 + q ^ 2)) * (1 / Real.sqrt (1 + q ^ 2)) = 2 * q / (1 + q ^ 2) := by
        field_simp
        rw [hs2]
      rw [this, h1q, hq_def]
      field_simp
    · rw [hθ, Real.sin_pi_div_two_sub, Real.cos_two_mul, Real.cos_arctan, div_pow, hs2, h1q]
      field_simp
      ring
  have hΩopen : IsOpen {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hθd : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      DifferentiableAt ℝ whitneyAngle y := fun y hy =>
    (hCDA y hy).differentiableAt (by simp)
  have hrd : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      DifferentiableAt ℝ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) y := by
    intro y hy
    have h0 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 0) := contDiff_apply ℝ ℝ 0
    have h1 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 1) := contDiff_apply ℝ ℝ 1
    exact (((h0.pow 2).add (h1.pow 2)).contDiffAt.sqrt (hΩr y hy).ne').differentiableAt
      (by simp)
  refine ⟨fun y hy => (hCDA y hy).contDiffWithinAt, ?_, ?_, hpolar, ?_, ?_⟩
  · intro y
    simp only [whitneyAngle, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_sq, neg_div, Real.arctan_neg]
    ring
  · intro y hy0
    have hr2 := hsq y
    have hr0 : 0 ≤ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := Real.sqrt_nonneg _
    have hy : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 := by
      by_contra hle
      push Not at hle
      nlinarith [mul_nonneg (sub_nonneg.2 hle) hr0]
    obtain ⟨⟨hlo, _⟩, hc, hs⟩ := hpolar y hy
    have hrpos : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := Real.sqrt_pos.mpr (hΩr y hy)
    have hcos : 0 < Real.cos (whitneyAngle y) := by
      by_contra hle
      push Not at hle
      nlinarith [mul_nonneg hrpos.le (neg_nonneg.2 hle)]
    have hhi : whitneyAngle y < Real.pi / 2 := by
      by_contra hle
      push Not at hle
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hpolar y hy |>.1.2])
      linarith
    have htan : y 1 / y 0 = Real.tan (whitneyAngle y) := by
      rw [Real.tan_eq_sin_div_cos]
      set r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hr_def
      set θ := whitneyAngle y with hθ_def
      rw [hc, hs]
      field_simp
    rw [htan, Real.arctan_tan hlo hhi]
  · intro y hy y' hy' h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    obtain ⟨_, hc, hs⟩ := hpolar y hy
    obtain ⟨_, hc', hs'⟩ := hpolar y' hy'
    funext i
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [hc, hc', h0, h1]
    · simp only [Fin.mk_one]
      rw [hs, hs', h0, h1]
  · intro y hy
    refine ⟨?_, ?_, ?_⟩
    · let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y' =>
        ![whitneyAngle y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]
      let L : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p =>
        ![p 1 * Real.cos (p 0), p 1 * Real.sin (p 0)]
      have hFd : DifferentiableAt ℝ F y := by
        rw [differentiableAt_pi]
        intro i
        fin_cases i
        · simpa [F] using hθd y hy
        · simpa [F] using hrd y hy
      have hLd : DifferentiableAt ℝ L (F y) := by
        rw [differentiableAt_pi]
        intro i
        fin_cases i
        · simp only [L, Fin.zero_eta, Matrix.cons_val_zero]
          fun_prop
        · simp only [L, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          fun_prop
      have heq : L ∘ F =ᶠ[𝓝 y] id := by
        filter_upwards [hΩopen.mem_nhds hy] with z hz
        obtain ⟨_, hc, hs⟩ := hpolar z hz
        funext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Function.comp_apply, id_eq]
          exact hc.symm
        · simp only [Fin.mk_one, Fin.isValue, Function.comp_apply, id_eq]
          exact hs.symm
      have hcomp : (fderiv ℝ L (F y)).comp (fderiv ℝ F y) = ContinuousLinearMap.id ℝ _ := by
        rw [← fderiv_comp y hLd hFd, heq.fderiv_eq, fderiv_id]
      intro v w hvw
      have := congrArg (fderiv ℝ L (F y)) hvw
      have hv := congrArg (fun T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => T v) hcomp
      have hw := congrArg (fun T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => T w) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
      rw [← hv, ← hw]
      exact this
    · have hhom : ∀ t : ℝ, 0 < t → whitneyAngle (t • y) = whitneyAngle y := by
        intro t ht
        simp only [whitneyAngle, Pi.smul_apply, smul_eq_mul]
        have h1 : (t * y 0) ^ 2 + (t * y 1) ^ 2 = t ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by ring
        rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le,
          show t * Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + t * y 1 =
            t * (Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1) by ring, mul_div_mul_left _ _ ht.ne']
      have hθF : HasFDerivAt whitneyAngle (fderiv ℝ whitneyAngle y) ((fun t : ℝ => t • y) 1) := by
        simpa using (hθd y hy).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => t • y) y 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
      have h1 := hθF.comp_hasDerivAt (1 : ℝ) hline
      have h2 : HasDerivAt (whitneyAngle ∘ fun t : ℝ => t • y) 0 1 := by
        refine (hasDerivAt_const (1 : ℝ) (whitneyAngle y)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds one_pos] with t ht
        exact hhom t ht
      exact h1.unique h2
    · have hr2 := hsq y
      have hrpos : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := Real.sqrt_pos.mpr (hΩr y hy)
      have hθF : HasFDerivAt whitneyAngle (fderiv ℝ whitneyAngle y)
          ((fun t : ℝ => y + t • (Pi.single 1 1 : Fin 2 → ℝ)) 0) := by
        simpa using (hθd y hy).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => y + t • (Pi.single 1 1 : Fin 2 → ℝ))
          (Pi.single 1 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 1 1 : Fin 2 → ℝ)).const_add y
      have h1 := hθF.comp_hasDerivAt (0 : ℝ) hline
      have hfun : (whitneyAngle ∘ fun t : ℝ => y + t • (Pi.single 1 1 : Fin 2 → ℝ)) =
          fun t : ℝ => Real.pi / 2 - 2 * Real.arctan
            (y 0 / (Real.sqrt (y 0 ^ 2 + (y 1 + t) ^ 2) + (y 1 + t))) := by
        funext t
        simp [whitneyAngle]
      rw [hfun] at h1
      have hs : HasDerivAt (fun t : ℝ => y 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 1)
      have hp : HasDerivAt (fun t : ℝ => y 0 ^ 2 + (y 1 + t) ^ 2) (2 * y 1) 0 := by
        simpa using (hs.pow 2).const_add (y 0 ^ 2)
      have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (y 0 ^ 2 + (y 1 + t) ^ 2))
          (2 * y 1 / (2 * Real.sqrt (y 0 ^ 2 + y 1 ^ 2))) 0 := by
        simpa using hp.sqrt (by simpa using (hΩr y hy).ne')
      have hden : HasDerivAt (fun t : ℝ => Real.sqrt (y 0 ^ 2 + (y 1 + t) ^ 2) + (y 1 + t))
          (2 * y 1 / (2 * Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) + 1) 0 := hsqrt.add hs
      have hq := (hasDerivAt_const (0 : ℝ) (y 0)).div hden (by simpa using hy.ne')
      have h2 := ((hq.arctan).const_mul 2).const_sub (Real.pi / 2)
      have h3 := h1.unique h2
      rw [h3]
      simp only [Pi.div_apply, add_zero, zero_mul, zero_sub]
      set r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hr_def
      have hD : 0 < r + y 1 := hy
      have hkey : (r + y 1) ^ 2 + y 0 ^ 2 = 2 * r * (r + y 1) := by nlinarith
      rw [← hr2]
      field_simp
      rw [hkey]
      ring

theorem polarCorner_estimates (y : Fin 2 → ℝ) (h0 : |y 0 + 1| < 1 / 4) (h1 : |y 1| < 1 / 4) :
    |-Real.sqrt (y 0 ^ 2 + y 1 ^ 2) - y 0| ≤ y 1 ^ 2 ∧
    |(Real.pi - whitneyAngle y) - y 1| ≤ 2 * |y 1| * (|y 0 + 1| + |y 1|) ∧
    0 ≤ (Real.pi - whitneyAngle y) * y 1 ∧ (Real.pi - whitneyAngle y = 0 ↔ y 1 = 0) ∧
    ‖fderiv ℝ (fun y' : Fin 2 → ℝ =>
        ![-Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2), Real.pi - whitneyAngle y']) y -
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ ≤ 4 * (|y 0 + 1| + |y 1|) := by
  obtain ⟨-, hrefl, hpos, -⟩ := whitneyAngle_spec
  have hθ : ∀ x : Fin 2 → ℝ, x 0 < 0 →
      Real.pi - whitneyAngle x = Real.arctan (x 1 * (-x 0)⁻¹) := by
    intro x hx
    have h := hpos ![-x 0, x 1] (by simp; linarith)
    rw [hrefl x] at h
    rw [h]
    simp [div_eq_mul_inv]
  have ha : y 0 < -3 / 4 := by
    have := (abs_lt.1 h0).2; linarith
  have ha' : -5 / 4 < y 0 := by
    have := (abs_lt.1 h0).1; linarith
  have hb : |y 1| < 1 / 4 := h1
  set r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hr
  have hq : 0 ≤ y 0 ^ 2 + y 1 ^ 2 := by positivity
  have hr2 : r ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt hq
  clear_value r
  have hr_ge : -y 0 ≤ r := by
    rw [hr]; exact (Real.le_sqrt (by linarith) hq).2 (by rw [neg_sq]; linarith [sq_nonneg (y 1)])
  have hr_le : r ≤ -y 0 + |y 1| := by
    rw [hr, Real.sqrt_le_left (by linarith [abs_nonneg (y 1)])]
    have e : (-y 0 + |y 1|) ^ 2 - (y 0 ^ 2 + y 1 ^ 2) = 2 * (-y 0 * |y 1|) := by
      rw [← sq_abs (y 1)]; ring
    have := mul_nonneg (show (0 : ℝ) ≤ -y 0 by linarith) (abs_nonneg (y 1))
    linarith
  have hr34 : 3 / 4 < r := by linarith
  have hb2 : y 1 ^ 2 ≤ |y 1| / 4 := by
    rw [← sq_abs, sq]
    have := mul_le_mul_of_nonneg_left h1.le (abs_nonneg (y 1))
    linarith
  have hne0 : y 0 ≠ 0 := by linarith
  set u := y 1 * (-y 0)⁻¹ with hu
  have hθy : Real.pi - whitneyAngle y = Real.arctan u := hθ y (by linarith)
  clear_value u
  have hna : 0 < -y 0 := by linarith
  have hu_abs : |u| ≤ 4 / 3 * |y 1| := by
    rw [hu, abs_mul, abs_inv, abs_of_pos hna]
    rw [← div_eq_mul_inv, div_le_iff₀ hna]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 / 3 * -y 0 by linarith) (abs_nonneg (y 1))
    linarith
  have hat : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |Real.arctan t - t| ≤ t ^ 2 := by
    intro t ht0 ht1
    set x := Real.arctan t with hx
    have hx0 : 0 ≤ x := Real.arctan_nonneg.2 ht0
    have hxpi : x < Real.pi / 2 := Real.arctan_lt_pi_div_two t
    have htan : Real.tan x = t := Real.tan_arctan t
    have hle : x ≤ t := htan ▸ Real.le_tan hx0 hxpi
    have hcos : 0 < Real.cos x := Real.cos_arctan_pos t
    have hsin : Real.sin x = t * Real.cos x := by
      rw [← htan, Real.tan_eq_sin_div_cos]; field_simp
    have h1 : Real.sin x ≤ x := Real.sin_le hx0
    have h2 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    have h3 : t * (1 - x ^ 2 / 2) ≤ x := by
      have := mul_le_mul_of_nonneg_left h2 ht0
      linarith
    rw [abs_le]
    constructor
    · have k1 := mul_le_mul hle hle hx0 ht0
      have k2 : t * x ^ 2 ≤ x ^ 2 := mul_le_of_le_one_left (sq_nonneg x) ht1
      rw [sq] at k2 ⊢
      linarith
    · linarith [sq_nonneg t]
  have hat' : |Real.arctan u - u| ≤ u ^ 2 := by
    have hu1 : |u| ≤ 1 := by linarith
    rcases le_total 0 u with hu0 | hu0
    · exact hat u hu0 (by rw [abs_of_nonneg hu0] at hu1; exact hu1)
    · have := hat (-u) (by linarith) (by rw [abs_of_nonpos hu0] at hu1; exact hu1)
      rw [Real.arctan_neg, neg_sq] at this
      rwa [show -Real.arctan u - -u = -(Real.arctan u - u) by ring, abs_neg] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsum : 0 ≤ r + y 0 := by linarith
    have hprod : (r + y 0) * (r - y 0) = y 1 ^ 2 := by linear_combination hr2
    rw [abs_of_nonpos (by linarith)]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ r - y 0 by linarith) hsum
    linarith
  · rw [hθy]
    have hub : |u - y 1| ≤ 4 / 3 * |y 1| * |y 0 + 1| := by
      have : u - y 1 = y 1 * (y 0 + 1) * (-y 0)⁻¹ := by
        rw [hu]; field_simp; ring
      rw [this, abs_mul, abs_mul, abs_inv, abs_of_pos hna, ← div_eq_mul_inv,
        div_le_iff₀ hna]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 / 3 * -y 0 by linarith)
        (mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 0 + 1)))
      linarith
    have hu2 : u ^ 2 ≤ 16 / 9 * y 1 ^ 2 := by
      rw [← sq_abs u, ← sq_abs (y 1)]
      exact (pow_le_pow_left₀ (abs_nonneg u) hu_abs 2).trans_eq (by ring)
    calc |Real.arctan u - y 1| = |(Real.arctan u - u) + (u - y 1)| := by ring_nf
      _ ≤ |Real.arctan u - u| + |u - y 1| := abs_add_le _ _
      _ ≤ 2 * |y 1| * (|y 0 + 1| + |y 1|) := by
        rw [← sq_abs (y 1)] at hu2
        have := mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 0 + 1))
        have := sq_nonneg |y 1|
        linarith
  · rw [hθy]
    rcases le_total 0 (y 1) with hb0 | hb0
    · have : 0 ≤ u := by rw [hu]; exact mul_nonneg hb0 (inv_nonneg.2 hna.le)
      exact mul_nonneg (Real.arctan_nonneg.2 this) hb0
    · have : u ≤ 0 := by rw [hu]; exact mul_nonpos_of_nonpos_of_nonneg hb0 (inv_nonneg.2 hna.le)
      exact mul_nonneg_of_nonpos_of_nonpos (Real.arctan_le_zero.2 this) hb0
  · rw [hθy, Real.arctan_eq_zero_iff, hu, mul_eq_zero]
    simp [hne0]
  · have hne' : -y 0 ≠ 0 := by linarith
    have hrpos : 0 < r := by linarith
    have hq0 : y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by rw [← hr2]; exact pow_ne_zero 2 hrpos.ne'
    obtain ⟨D0, hD0, hD0v⟩ : ∃ D : (Fin 2 → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun x : Fin 2 → ℝ => -Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) D y ∧
        ∀ v, D v = -(y 0 * v 0 + y 1 * v 1) / r := by
      have e0 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
        hasFDerivAt_apply (0 : Fin 2) y
      have e1 : HasFDerivAt (fun x : Fin 2 → ℝ => x 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y :=
        hasFDerivAt_apply (1 : Fin 2) y
      have e2 := (e0.pow 2).add (e1.pow 2)
      have e3 := (e2.sqrt hq0).neg
      refine ⟨_, e3, fun v => ?_⟩
      simp [← hr]
      field_simp
    obtain ⟨D1, hD1, hD1v⟩ : ∃ D : (Fin 2 → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun x : Fin 2 → ℝ => Real.pi - whitneyAngle x) D y ∧
        ∀ v, D v = (y 1 * v 0 - y 0 * v 1) / r ^ 2 := by
      have e0 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
        hasFDerivAt_apply (0 : Fin 2) y
      have e1 : HasFDerivAt (fun x : Fin 2 → ℝ => x 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y :=
        hasFDerivAt_apply (1 : Fin 2) y
      have e2 := (hasDerivAt_inv hne').comp_hasFDerivAt y e0.neg
      have e3 := (e1.mul e2).arctan
      refine ⟨_, e3.congr_of_eventuallyEq ?_, fun v => ?_⟩
      · have hopen : IsOpen {x : Fin 2 → ℝ | x 0 < 0} :=
          isOpen_lt (continuous_apply 0) continuous_const
        filter_upwards [hopen.mem_nhds (show y 0 < 0 by linarith)] with x hx
        rw [hθ x hx]
        rfl
      · simp only [Fin.isValue, Pi.mul_apply, Function.comp_apply, Pi.neg_apply, inv_neg, mul_neg, even_two, Even.neg_pow, one_div, smul_neg, neg_smul, neg_neg, smul_add, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, neg_apply]
        rw [hr2]
        field_simp
        ring
    have hF : HasFDerivAt (fun y' : Fin 2 → ℝ =>
        ![-Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2), Real.pi - whitneyAngle y'])
        (ContinuousLinearMap.pi ![D0, D1]) y := by
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      fin_cases i
      · simpa using hD0
      · simpa using hD1
    have hFd := hF.fderiv
    rw [hFd]
    have hS : 0 ≤ |y 0 + 1| + |y 1| := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hN : 0 ≤ ‖v‖ := norm_nonneg v
    have hv0 : |v 0| ≤ ‖v‖ := by simpa using norm_le_pi_norm v 0
    have hv1 : |v 1| ≤ ‖v‖ := by simpa using norm_le_pi_norm v 1
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · simp only [sub_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.id_apply, Pi.sub_apply, Real.norm_eq_abs]
      simp only [Fin.zero_eta, Matrix.cons_val_zero, hD0v]
      have hc : |-y 0 - r| ≤ |y 1| := by
        rw [abs_le]; constructor <;> linarith
      rw [show -(y 0 * v 0 + y 1 * v 1) / r - v 0 = ((-y 0 - r) * v 0 - y 1 * v 1) / r by
        field_simp; ring, abs_div, abs_of_pos hrpos, div_le_iff₀ hrpos]
      calc |(-y 0 - r) * v 0 - y 1 * v 1| ≤ |(-y 0 - r) * v 0| + |y 1 * v 1| := abs_sub _ _
        _ = |-y 0 - r| * |v 0| + |y 1| * |v 1| := by rw [abs_mul, abs_mul]
        _ ≤ |y 1| * ‖v‖ + |y 1| * ‖v‖ := by
          gcongr
        _ ≤ 4 * (|y 0 + 1| + |y 1|) * ‖v‖ * r := by
          have k1 : |y 1| * ‖v‖ ≤ (|y 0 + 1| + |y 1|) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (y 0 + 1)]) hN
          have k0 : 0 ≤ (|y 0 + 1| + |y 1|) * ‖v‖ := mul_nonneg hS hN
          have k2 : 0 ≤ (|y 0 + 1| + |y 1|) * ‖v‖ * (r - 3 / 4) :=
            mul_nonneg (mul_nonneg hS hN) (by linarith)
          linarith
    · simp only [sub_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.id_apply, Pi.sub_apply, Real.norm_eq_abs]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hD1v]
      have hr2pos : 0 < r ^ 2 := by positivity
      have hc : |-y 0 - r ^ 2| ≤ 5 / 4 * |y 0 + 1| + |y 1| / 4 := by
        rw [hr2, show -y 0 - (y 0 ^ 2 + y 1 ^ 2) = (-y 0) * (y 0 + 1) - y 1 ^ 2 by ring]
        calc |(-y 0) * (y 0 + 1) - y 1 ^ 2| ≤ |(-y 0) * (y 0 + 1)| + |y 1 ^ 2| := abs_sub _ _
          _ = (-y 0) * |y 0 + 1| + y 1 ^ 2 := by
            rw [abs_mul, abs_of_pos hna, abs_of_nonneg (sq_nonneg (y 1))]
          _ ≤ 5 / 4 * |y 0 + 1| + |y 1| / 4 := by
            have := mul_le_mul_of_nonneg_right (show -y 0 ≤ 5 / 4 by linarith)
              (abs_nonneg (y 0 + 1))
            linarith
      rw [show (y 1 * v 0 - y 0 * v 1) / r ^ 2 - v 1 = (y 1 * v 0 + (-y 0 - r ^ 2) * v 1) / r ^ 2 by
        field_simp; ring, abs_div, abs_of_pos hr2pos, div_le_iff₀ hr2pos]
      calc |y 1 * v 0 + (-y 0 - r ^ 2) * v 1| ≤ |y 1 * v 0| + |(-y 0 - r ^ 2) * v 1| :=
            abs_add_le _ _
        _ = |y 1| * |v 0| + |-y 0 - r ^ 2| * |v 1| := by rw [abs_mul, abs_mul]
        _ ≤ |y 1| * ‖v‖ + (5 / 4 * |y 0 + 1| + |y 1| / 4) * ‖v‖ := by
          gcongr
        _ ≤ 4 * (|y 0 + 1| + |y 1|) * ‖v‖ * r ^ 2 := by
          have hr2b : 9 / 16 ≤ r ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hr34.le 2
            norm_num at this ⊢; linarith
          have k1 : |y 1| * ‖v‖ ≤ (|y 0 + 1| + |y 1|) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (y 0 + 1)]) hN
          have k1' : |y 0 + 1| * ‖v‖ ≤ (|y 0 + 1| + |y 1|) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (y 1)]) hN
          have k0 : 0 ≤ (|y 0 + 1| + |y 1|) * ‖v‖ := mul_nonneg hS hN
          have k2 : 0 ≤ (|y 0 + 1| + |y 1|) * ‖v‖ * (r ^ 2 - 9 / 16) :=
            mul_nonneg (mul_nonneg hS hN) (by linarith)
          linarith

theorem exists_cornerInterp :
    ∃ r₀ ρ₀ : ℝ, 0 < r₀ ∧ 2 * r₀ < ρ₀ ∧ ρ₀ ≤ 1 / 32 ∧ ∃ g : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ContDiffOn ℝ ∞ g {y | -1 - r₀ < y 0 ∧ y 0 < 0 ∧ |y 1| < r₀} ∧
      (∀ y : Fin 2 → ℝ, -1 + 2 * ρ₀ ≤ y 0 → g y = y) ∧
      (∀ y : Fin 2 → ℝ, y 0 < -1 + ρ₀ →
        g y = ![-Real.sqrt (y 0 ^ 2 + y 1 ^ 2), Real.pi - whitneyAngle y]) ∧
      (∀ t : ℝ, t < 0 → g ![t, 0] = ![t, 0]) ∧
      ∀ y : Fin 2 → ℝ, -1 - r₀ < y 0 → y 0 < 0 → |y 1| < r₀ →
        |g y 0 - y 0| ≤ |y 1| ∧ |g y 1| ≤ 2 * |y 1| ∧ (g y 1 = 0 ↔ y 1 = 0) ∧
        ‖fderiv ℝ g y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ ≤ 1 / 2 := by
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ρ₀ = 1 / 64 := ⟨_, rfl⟩
  have hρpos : 0 < ρ₀ := by rw [hρ₀]; norm_num
  have hstC : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hstC.continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (by norm_num))
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = ρ₀ / (4 * (C + 1)) := ⟨_, rfl⟩
  have hrpos : 0 < r₀ := by rw [hr₀]; positivity
  have hr_eq : r₀ * (4 * (C + 1)) = ρ₀ := by rw [hr₀]; field_simp
  have h2r : 2 * r₀ < ρ₀ := by nlinarith
  have hrρ : r₀ ≤ ρ₀ := by nlinarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ → ℝ,
      lam = fun s => Real.smoothTransition ((2 * ρ₀ - s) / ρ₀) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      P = fun y => ![-Real.sqrt (y 0 ^ 2 + y 1 ^ 2), Real.pi - whitneyAngle y] := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      g = fun y => y + lam (y 0 + 1) • (P y - y) := ⟨_, rfl⟩
  have hP0 : ∀ y, P y 0 = -Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := fun y => by simp [hP]
  have hP1 : ∀ y, P y 1 = Real.pi - whitneyAngle y := fun y => by simp [hP]
  have hg0 : ∀ y, g y 0 = y 0 + lam (y 0 + 1) * (P y 0 - y 0) := fun y => by simp [hg]
  have hg1 : ∀ y, g y 1 = y 1 + lam (y 0 + 1) * (P y 1 - y 1) := fun y => by simp [hg]
  have hlam_zero : ∀ s, 2 * ρ₀ ≤ s → lam s = 0 := by
    intro s hs
    rw [hlam]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hρpos.le)
  have hlam_one : ∀ s, s ≤ ρ₀ → lam s = 1 := by
    intro s hs
    rw [hlam]
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hρpos]
    linarith
  have hlam01 : ∀ s, 0 ≤ lam s ∧ lam s ≤ 1 := fun s => by
    rw [hlam]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlamS : ContDiff ℝ ∞ lam := by
    rw [hlam]
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)
  have hlamD : ∀ s, HasDerivAt lam
      (deriv Real.smoothTransition ((2 * ρ₀ - s) / ρ₀) * (-1 / ρ₀)) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => (2 * ρ₀ - x) / ρ₀) (-1 / ρ₀) s :=
      ((hasDerivAt_id' s).const_sub (2 * ρ₀)).div_const ρ₀
    have h2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((2 * ρ₀ - s) / ρ₀)) ((2 * ρ₀ - s) / ρ₀) :=
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
    rw [hlam]
    exact h2.comp s h1
  have hΩ : ∀ y : Fin 2 → ℝ, y 0 < 0 → 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 := by
    intro y hy
    have h1 : |y 1| < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith [neg_abs_le (y 1)]
  have hΩopen : IsOpen {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hWsmooth := (whitneyAngle_spec).1
  have hOpenNeg : IsOpen {y : Fin 2 → ℝ | y 0 < 0} :=
    isOpen_lt (continuous_apply 0) continuous_const
  have hPsmooth : ContDiffOn ℝ ∞ P {y | y 0 < 0} := by
    intro y hy
    have hy' : y 0 < 0 := hy
    apply ContDiffAt.contDiffWithinAt
    rw [contDiffAt_pi, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [show (fun x => P x 0) = fun x => -Real.sqrt (x 0 ^ 2 + x 1 ^ 2) from funext hP0]
      refine ContDiffAt.neg (ContDiffAt.sqrt (by fun_prop) ?_)
      have : 0 < y 0 ^ 2 + y 1 ^ 2 := by nlinarith [sq_nonneg (y 1)]
      exact this.ne'
    · rw [show (fun x => P x 1) = fun x => Real.pi - whitneyAngle x from funext hP1]
      exact contDiffAt_const.sub (hWsmooth.contDiffAt (hΩopen.mem_nhds (hΩ y hy')))
  have hgS : ContDiffOn ℝ ∞ g {y : Fin 2 → ℝ | y 0 < 0} := by
    rw [hg]
    exact contDiffOn_id.add
      (((hlamS.comp (by fun_prop : ContDiff ℝ ∞ fun y : Fin 2 → ℝ => y 0 + 1)).contDiffOn).smul
        (hPsmooth.sub contDiffOn_id))
  have hg_id : ∀ y : Fin 2 → ℝ, -1 + 2 * ρ₀ ≤ y 0 → g y = y := by
    intro y hy
    rw [hg]
    simp only [hlam_zero (y 0 + 1) (by linarith), zero_smul, add_zero]
  refine ⟨r₀, ρ₀, hrpos, h2r, by rw [hρ₀]; norm_num, g, ?_, hg_id, ?_, ?_, ?_⟩
  · exact hgS.mono fun y hy => hy.2.1
  · intro y hy
    rw [hg, hP]
    simp only [hlam_one (y 0 + 1) (by linarith), one_smul, add_sub_cancel]
  · intro t ht
    have hPt : P ![t, 0] = ![t, 0] := by
      rw [hP]
      ext i
      fin_cases i
      · simp [Real.sqrt_sq_eq_abs, abs_of_neg ht]
      · simp only [whitneyAngle]
        simp [Real.sqrt_sq_eq_abs, abs_of_neg ht, div_neg, div_self ht.ne, Real.arctan_neg,
          Real.arctan_one]
        ring
    rw [hg]
    simp [hPt]
  · intro y hy0 hy0' hy1
    by_cases hA : y 0 + 1 < 3 * ρ₀
    · have hb0 : |y 0 + 1| < 1 / 4 := by
        rw [abs_lt]; constructor <;> [linarith; (rw [hρ₀] at hA; linarith)]
      have hρ4 : 3 * ρ₀ + r₀ ≤ 1 / 16 := by rw [hρ₀] at hrρ ⊢; linarith
      have hb1 : |y 1| < 1 / 4 := by linarith
      have hs : |y 0 + 1| + |y 1| ≤ 3 * ρ₀ + r₀ := by
        have : |y 0 + 1| < 3 * ρ₀ := by rw [abs_lt]; constructor <;> linarith
        linarith
      obtain ⟨E1, E2, -, -, E5⟩ := polarCorner_estimates y hb0 hb1
      rw [← hP0, ← hP1] at *
      rw [← hP] at E5
      have hy1le : y 1 ^ 2 ≤ |y 1| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (y 1)]
      have hE2' : |P y 1 - y 1| ≤ |y 1| / 8 := by
        refine E2.trans ?_
        nlinarith [abs_nonneg (y 1)]
      obtain ⟨hl0, hl1⟩ := hlam01 (y 0 + 1)
      have hd0 : |g y 0 - y 0| ≤ |y 1| := by
        rw [hg0, add_sub_cancel_left, abs_mul, abs_of_nonneg hl0]
        nlinarith [abs_nonneg (P y 0 - y 0)]
      have hd1 : |g y 1 - y 1| ≤ |y 1| / 8 := by
        rw [hg1, add_sub_cancel_left, abs_mul, abs_of_nonneg hl0]
        nlinarith [abs_nonneg (P y 1 - y 1)]
      refine ⟨hd0, ?_, ?_, ?_⟩
      · have := abs_sub_abs_le_abs_sub (g y 1) (y 1)
        linarith [abs_nonneg (y 1)]
      · constructor
        · intro h0
          rw [h0] at hd1
          by_contra hne
          have := abs_pos.2 hne
          rw [zero_sub, abs_neg] at hd1
          linarith
        · intro h0
          rw [h0, abs_zero, sub_zero] at hd1
          exact abs_nonpos_iff.1 (by linarith)
      · have hyneg : y 0 < 0 := hy0'
        have hPd : HasFDerivAt P (fderiv ℝ P y) y :=
          ((hPsmooth.contDiffAt (hOpenNeg.mem_nhds hyneg)).differentiableAt
            (by simp)).hasFDerivAt
        set L : ℝ := deriv Real.smoothTransition ((2 * ρ₀ - (y 0 + 1)) / ρ₀) * (-1 / ρ₀) with hL
        have hc : HasFDerivAt (fun z : Fin 2 → ℝ => lam (z 0 + 1))
            (L • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
          (hlamD (y 0 + 1)).comp_hasFDerivAt y ((hasFDerivAt_apply 0 y).add_const 1)
        have hgd : HasFDerivAt g (ContinuousLinearMap.id ℝ (Fin 2 → ℝ) +
            (lam (y 0 + 1) • (fderiv ℝ P y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) +
              (L • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight
                (P y - y))) y := by
          have := (hasFDerivAt_id y).add (hc.smul (hPd.sub (hasFDerivAt_id y)))
          convert this using 1
          · rw [hg]
            rfl
          · rfl
        rw [hgd.fderiv, add_sub_cancel_left]
        have hproj : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
            simpa using norm_le_pi_norm x 0
        have harg : (2 * ρ₀ - (y 0 + 1)) / ρ₀ ∈ Icc (-1 : ℝ) 3 := by
          constructor
          · rw [le_div_iff₀ hρpos]; linarith
          · rw [div_le_iff₀ hρpos]; linarith
        have hLb : |L| ≤ C / ρ₀ := by
          rw [hL, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hρpos]
          have := hC _ harg
          rw [Real.norm_eq_abs] at this
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right this hρpos.le
        have hv : ‖P y - y‖ ≤ |y 1| := by
          rw [pi_norm_le_iff_of_nonneg (abs_nonneg _), Fin.forall_fin_two]
          simp only [Pi.sub_apply, Real.norm_eq_abs]
          exact ⟨by linarith, by linarith [abs_nonneg (y 1)]⟩
        have hDP : ‖fderiv ℝ P y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ ≤ 1 / 4 := by
          rw [hρ₀] at hs hrρ
          linarith
        have hCr : C / ρ₀ * r₀ ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hρpos, ← hr_eq]
          nlinarith
        calc ‖lam (y 0 + 1) • (fderiv ℝ P y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) +
              (L • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight
                (P y - y)‖
            ≤ ‖lam (y 0 + 1) • (fderiv ℝ P y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ))‖ +
              ‖(L • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight
                (P y - y)‖ := norm_add_le _ _
          _ = |lam (y 0 + 1)| * ‖fderiv ℝ P y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ +
              |L| * ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0‖ *
                ‖P y - y‖ := by
            rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
              Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 1 * (1 / 4) + C / ρ₀ * 1 * r₀ := by
            rw [abs_of_nonneg hl0]
            gcongr
            exact hv.trans hy1.le
          _ ≤ 1 / 2 := by linarith
    · replace hA := not_lt.1 hA
      have hgy : g y = y := hg_id y (by linarith)
      refine ⟨by rw [hgy, sub_self, abs_zero]; exact abs_nonneg _,
        by rw [hgy]; linarith [abs_nonneg (y 1)], by rw [hgy], ?_⟩
      have hev : g =ᶠ[𝓝 y] id := by
        have hopen : IsOpen {z : Fin 2 → ℝ | -1 + 2 * ρ₀ < z 0} :=
          isOpen_lt continuous_const (continuous_apply 0)
        filter_upwards [hopen.mem_nhds (show -1 + 2 * ρ₀ < y 0 by linarith)] with z hz
        exact hg_id z hz.le
      rw [hev.fderiv_eq, fderiv_id, sub_self, norm_zero]
      norm_num

theorem exists_diameterReparam :
    ∃ r₀ ρ₀ : ℝ, 0 < r₀ ∧ 2 * r₀ < ρ₀ ∧ ρ₀ < 1 / 2 ∧ ∃ σ τ : (Fin 2 → ℝ) → ℝ,
      ContDiffOn ℝ ∞ σ {y | |y 0| < 1 + r₀ ∧ |y 1| < r₀} ∧
      ContDiffOn ℝ ∞ τ {y | |y 0| < 1 + r₀ ∧ |y 1| < r₀} ∧
      (∀ y : Fin 2 → ℝ, |y 0| < 1 + r₀ → |y 1| < r₀ → (τ y = 0 ↔ y 1 = 0)) ∧
      (∀ t : ℝ, |t| < 1 + r₀ → σ ![t, 0] = t) ∧
      (∀ y : Fin 2 → ℝ, |y 0| < 1 + r₀ → |y 1| < r₀ →
        |σ y - y 0| ≤ |y 1| ∧ |τ y| ≤ 2 * |y 1|) ∧
      InjOn (fun y => ![σ y, τ y]) {y | |y 0| < 1 + r₀ ∧ |y 1| < r₀} ∧
      (∀ y : Fin 2 → ℝ, |y 0| < 1 + r₀ → |y 1| < r₀ →
        Function.Injective (fderiv ℝ (fun y' : Fin 2 → ℝ => ![σ y', τ y']) y)) ∧
      (∀ y : Fin 2 → ℝ, |y 0| < 1 + r₀ → |y 1| < r₀ → y 0 < -1 + ρ₀ →
        σ y = -Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ∧ τ y = Real.pi - whitneyAngle y) ∧
      ∀ y : Fin 2 → ℝ, |y 0| < 1 + r₀ → |y 1| < r₀ → 1 - ρ₀ < y 0 →
        σ y = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ∧ τ y = whitneyAngle y := by
  obtain ⟨r₀, ρ₀, hr₀, hrρ, hρ, g, hg, hgid, hgpol, hgaxis, hgest⟩ := exists_cornerInterp
  obtain ⟨Rl, hRl⟩ : ∃ Rl : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ), ∀ y, Rl y = ![-y 0, y 1] :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun y => ![-y 0, y 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp }, fun y => rfl⟩
  have hRl0 : ∀ y, Rl y 0 = -y 0 := fun y => by simp [hRl]
  have hRl1 : ∀ y, Rl y 1 = y 1 := fun y => by simp [hRl]
  have hRR : ∀ y, Rl (Rl y) = y := fun y => by ext i; fin_cases i <;> simp [hRl]
  have hRnorm : ‖Rl‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, hRl0, norm_neg]
      exact norm_le_pi_norm v 0
    · simp only [Fin.mk_one, Fin.isValue, hRl1]
      exact norm_le_pi_norm v 1
  obtain ⟨Gm, hGdef⟩ : ∃ Gm : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ∀ y, Gm y = if y 0 ≤ 0 then g y else Rl (g (Rl y)) := ⟨_, fun y => rfl⟩
  set S : Set (Fin 2 → ℝ) := {y | |y 0| < 1 + r₀ ∧ |y 1| < r₀} with hS
  set Ω : Set (Fin 2 → ℝ) := {y | -1 - r₀ < y 0 ∧ y 0 < 0 ∧ |y 1| < r₀} with hΩ
  have hΩo : IsOpen Ω := by
    refine (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        (isOpen_lt (continuous_apply 1).abs continuous_const))
  have hSo : IsOpen S :=
    (isOpen_lt (continuous_apply 0).abs continuous_const).inter
      (isOpen_lt (continuous_apply 1).abs continuous_const)
  have hSc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hx0 := abs_lt.1 hx.1
    have hx1 := abs_lt.1 hx.2
    have hy0 := abs_lt.1 hy.1
    have hy1 := abs_lt.1 hy.2
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · rcases ha.eq_or_lt with h | h
      · subst h; simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    · rcases ha.eq_or_lt with h | h
      · subst h; simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    · rcases ha.eq_or_lt with h | h
      · subst h; simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    · rcases ha.eq_or_lt with h | h
      · subst h; simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
  have hgAt : ∀ y ∈ Ω, ContDiffAt ℝ ∞ g y := fun y hy => hg.contDiffAt (hΩo.mem_nhds hy)
  have hGneg : ∀ y, y 0 ≤ 0 → Gm y = g y := fun y hy => by simp [hGdef, hy]
  have hGpos : ∀ y, 0 < y 0 → Gm y = Rl (g (Rl y)) := fun y hy => by simp [hGdef, not_le.2 hy]
  have hGid : ∀ z : Fin 2 → ℝ, |z 0| ≤ 1 - 2 * ρ₀ → Gm z = z := by
    intro z hz
    by_cases h : z 0 ≤ 0
    · rw [hGneg z h]
      exact hgid z (by linarith [neg_abs_le (z 0)])
    · rw [hGpos z (not_le.1 h), hgid (Rl z) (by rw [hRl0]; linarith [le_abs_self (z 0)]), hRR]
  have hmemΩ : ∀ y ∈ S, y 0 < 0 → y ∈ Ω := fun y hy h =>
    ⟨by linarith [neg_abs_le (y 0), hy.1], h, hy.2⟩
  have hmemΩ' : ∀ y ∈ S, 0 < y 0 → Rl y ∈ Ω := fun y hy h =>
    ⟨by rw [hRl0]; linarith [le_abs_self (y 0), hy.1], by rw [hRl0]; linarith,
      by rw [hRl1]; exact hy.2⟩
  have hloc : ∀ y ∈ S, ContDiffAt ℝ ∞ Gm y ∧
      ‖fderiv ℝ Gm y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)‖ ≤ 1 / 2 := by
    intro y hy
    rcases lt_trichotomy (y 0) 0 with h | h | h
    · have hyΩ : y ∈ Ω := hmemΩ y hy h
      have hev : Gm =ᶠ[𝓝 y] g := by
        filter_upwards [(isOpen_lt (continuous_apply 0) continuous_const).mem_nhds h] with z hz
        exact hGneg z (le_of_lt hz)
      refine ⟨(hgAt y hyΩ).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      exact (hgest y hyΩ.1 hyΩ.2.1 hyΩ.2.2).2.2.2
    · have hev : Gm =ᶠ[𝓝 y] id := by
        filter_upwards [(isOpen_lt (continuous_apply 0).abs continuous_const).mem_nhds
          (show |y 0| < 1 - 2 * ρ₀ by rw [h, abs_zero]; linarith)] with z hz
        exact hGid z (le_of_lt hz)
      refine ⟨contDiffAt_id.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq, fderiv_id, sub_self, norm_zero]
      norm_num
    · have hyΩ : Rl y ∈ Ω := hmemΩ' y hy h
      have hev : Gm =ᶠ[𝓝 y] fun z => Rl (g (Rl z)) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds h] with z hz
        exact hGpos z hz
      have hcd : ContDiffAt ℝ ∞ (fun z => Rl (g (Rl z))) y :=
        Rl.contDiff.contDiffAt.comp y ((hgAt _ hyΩ).comp y Rl.contDiff.contDiffAt)
      refine ⟨hcd.congr_of_eventuallyEq hev, ?_⟩
      have hgd : DifferentiableAt ℝ g (Rl y) := (hgAt _ hyΩ).differentiableAt (by simp)
      have hfd : HasFDerivAt (fun z => Rl (g (Rl z)))
          (Rl.comp ((fderiv ℝ g (Rl y)).comp Rl)) y :=
        Rl.hasFDerivAt.comp y (hgd.hasFDerivAt.comp y Rl.hasFDerivAt)
      rw [hev.fderiv_eq, hfd.fderiv]
      have hb := (hgest (Rl y) hyΩ.1 hyΩ.2.1 hyΩ.2.2).2.2.2
      set A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
        fderiv ℝ g (Rl y) - ContinuousLinearMap.id ℝ (Fin 2 → ℝ) with hA
      have heq : Rl.comp ((fderiv ℝ g (Rl y)).comp Rl) - ContinuousLinearMap.id ℝ (Fin 2 → ℝ) =
          Rl.comp (A.comp Rl) := by
        ext1 v
        rw [hA]
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_sub, hRR]
      rw [heq]
      have h1 := ContinuousLinearMap.opNorm_comp_le Rl (A.comp Rl)
      have h2 := ContinuousLinearMap.opNorm_comp_le A Rl
      have hA0 := norm_nonneg A
      have hR0 := norm_nonneg Rl
      have h3 : ‖A‖ * ‖Rl‖ ≤ 1 / 2 := by nlinarith
      have h4 : ‖Rl‖ * (‖A‖ * ‖Rl‖) ≤ 1 / 2 := by nlinarith [mul_nonneg hA0 hR0]
      have h5 := mul_le_mul_of_nonneg_left h2 hR0
      linarith
  have hbd : ∀ y ∈ S, |Gm y 0 - y 0| ≤ |y 1| ∧ |Gm y 1| ≤ 2 * |y 1| ∧
      (Gm y 1 = 0 ↔ y 1 = 0) := by
    intro y hy
    rcases lt_trichotomy (y 0) 0 with h | h | h
    · have hyΩ : y ∈ Ω := hmemΩ y hy h
      rw [hGneg y h.le]
      exact (hgest y hyΩ.1 hyΩ.2.1 hyΩ.2.2).imp id (fun h' => h'.imp id (fun h'' => h''.1))
    · rw [hGid y (by rw [h, abs_zero]; linarith)]
      refine ⟨by simp, by linarith [abs_nonneg (y 1)], Iff.rfl⟩
    · have hyΩ : Rl y ∈ Ω := hmemΩ' y hy h
      obtain ⟨e1, e2, e3, -⟩ := hgest (Rl y) hyΩ.1 hyΩ.2.1 hyΩ.2.2
      rw [hGpos y h, hRl0, hRl1]
      rw [hRl0, hRl1] at e1
      rw [hRl1] at e2 e3
      refine ⟨?_, e2, e3⟩
      rw [show -g (Rl y) 0 - y 0 = -(g (Rl y) 0 - -y 0) by ring, abs_neg]
      exact e1
  have hGm : ContDiffOn ℝ ∞ Gm S := fun y hy => (hloc y hy).1.contDiffWithinAt
  have hfun : (fun y' : Fin 2 → ℝ => ![Gm y' 0, Gm y' 1]) = Gm := by
    funext y'
    ext i
    fin_cases i <;> rfl
  refine ⟨r₀, ρ₀, hr₀, hrρ, by linarith, fun y => Gm y 0, fun y => Gm y 1,
    contDiffOn_pi.1 hGm 0, contDiffOn_pi.1 hGm 1,
    fun y h0 h1 => (hbd y ⟨h0, h1⟩).2.2, ?_, fun y h0 h1 => ⟨(hbd y ⟨h0, h1⟩).1,
      (hbd y ⟨h0, h1⟩).2.1⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases lt_trichotomy t 0 with h | h | h
    · change Gm ![t, 0] 0 = t
      rw [hGneg _ (by simp only [Fin.isValue, Matrix.cons_val_zero]; exact h.le), hgaxis t h]
      simp
    · change Gm ![t, 0] 0 = t
      rw [hGid _ (by simp [h]; linarith)]
      simp
    · change Gm ![t, 0] 0 = t
      have hR : Rl ![t, 0] = ![-t, 0] := by simp [hRl]
      rw [hGpos _ (by simp only [Fin.isValue, Matrix.cons_val_zero]; exact h), hR, hgaxis (-t) (by linarith)]
      simp [hRl]
  · intro x hx y hy hxy
    have hxy' : Gm x = Gm y := by
      have := hxy
      simp only at this
      rw [← congrFun hfun x, ← congrFun hfun y]
      exact this
    have hdiff : ∀ z ∈ S, DifferentiableAt ℝ (fun w => Gm w - w) z := fun z hz =>
      ((hloc z hz).1.differentiableAt (by simp)).sub differentiableAt_fun_id
    have hbound : ∀ z ∈ S, ‖fderiv ℝ (fun w => Gm w - w) z‖ ≤ 1 / 2 := by
      intro z hz
      rw [fderiv_fun_sub ((hloc z hz).1.differentiableAt (by simp)) differentiableAt_fun_id,
        fderiv_fun_id]
      exact (hloc z hz).2
    have key := hSc.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hx hy
    rw [hxy', show Gm y - y - (Gm y - x) = x - y by abel] at key
    have hn : ‖x - y‖ = 0 := by
      have := norm_nonneg (x - y)
      rw [norm_sub_rev y x] at key
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 hn)
  · intro y h0 h1
    have hy : y ∈ S := ⟨h0, h1⟩
    rw [hfun]
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h2 := (hloc y hy).2
    have h3 : ‖(fderiv ℝ Gm y - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) v‖ ≤ 1 / 2 * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    rw [sub_apply, hv, ContinuousLinearMap.id_apply, zero_sub, norm_neg] at h3
    have : ‖v‖ = 0 := by linarith [norm_nonneg v]
    exact norm_eq_zero.1 this
  · intro y h0 h1 hc
    have hneg : y 0 ≤ 0 := by linarith
    change Gm y 0 = _ ∧ Gm y 1 = _
    rw [hGneg y hneg, hgpol y hc]
    simp
  · intro y h0 h1 hc
    have hpos : 0 < y 0 := by linarith
    change Gm y 0 = _ ∧ Gm y 1 = _
    have hc' : Rl y 0 < -1 + ρ₀ := by rw [hRl0]; linarith
    rw [hGpos y hpos, hgpol (Rl y) hc', hRl0, hRl1]
    have hw : whitneyAngle (Rl y) = Real.pi - whitneyAngle y := by
      rw [hRl]
      exact whitneyAngle_spec.2.1 y
    rw [hw]
    simp [hRl]

end DifferentialGeometry.Topology
end
