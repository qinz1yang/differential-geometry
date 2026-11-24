module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Analysis.Complex.Trigonometric
public import DifferentialGeometry.Analysis.Complex.Continuity
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import DifferentialGeometry.Analysis.Real.Reciprocal
public import DifferentialGeometry.Analysis.Real.TrigBounds
public import DifferentialGeometry.Geometry.Curvature.IndexFormPointwiseGE
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff

namespace DifferentialGeometry.Geometry.Euclidean


structure EuclidShape where
  p₁ : ℕ
  p₂ : ℕ
  p₃ : ℕ
  two_le_p₁ : 2 ≤ p₁
  two_le_p₂ : 2 ≤ p₂
  two_le_p₃ : 2 ≤ p₃
  sum_inv : (1 / p₁ + 1 / p₂ + 1 / p₃ : ℝ) = 1

namespace EuclidShape

variable (σ : EuclidShape)

def θ₁ : ℝ := Real.pi / σ.p₁

def θ₂ : ℝ := Real.pi / σ.p₂

def θ₃ : ℝ := Real.pi / σ.p₃

theorem p_pos_aux {p : ℕ} (hp : 2 ≤ p) : (2 : ℝ) ≤ p := by exact_mod_cast hp

theorem θ_pos_aux {p : ℕ} (hp : 2 ≤ p) : 0 < Real.pi / p := by
  have := p_pos_aux hp
  have := Real.pi_pos
  positivity

theorem θ_le_aux {p : ℕ} (hp : 2 ≤ p) : Real.pi / p ≤ Real.pi / 2 := by
  have := p_pos_aux hp
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) this

theorem θ₁_pos : 0 < σ.θ₁ := θ_pos_aux σ.two_le_p₁

theorem θ₂_pos : 0 < σ.θ₂ := θ_pos_aux σ.two_le_p₂

theorem θ₃_pos : 0 < σ.θ₃ := θ_pos_aux σ.two_le_p₃

theorem θ₁_le : σ.θ₁ ≤ Real.pi / 2 := θ_le_aux σ.two_le_p₁

theorem θ₂_le : σ.θ₂ ≤ Real.pi / 2 := θ_le_aux σ.two_le_p₂

theorem θ₃_le : σ.θ₃ ≤ Real.pi / 2 := θ_le_aux σ.two_le_p₃

theorem θ_sum : σ.θ₁ + σ.θ₂ + σ.θ₃ = Real.pi := by
  have h := σ.sum_inv
  unfold θ₁ θ₂ θ₃
  have : Real.pi / σ.p₁ + Real.pi / σ.p₂ + Real.pi / σ.p₃ =
      Real.pi * (1 / σ.p₁ + 1 / σ.p₂ + 1 / σ.p₃) := by ring
  rw [this, h, mul_one]

theorem θ₁_mul : σ.θ₁ * σ.p₁ = Real.pi := by
  have := p_pos_aux σ.two_le_p₁
  unfold θ₁
  field_simp

theorem θ₂_mul : σ.θ₂ * σ.p₂ = Real.pi := by
  have := p_pos_aux σ.two_le_p₂
  unfold θ₂
  field_simp

theorem θ₃_mul : σ.θ₃ * σ.p₃ = Real.pi := by
  have := p_pos_aux σ.two_le_p₃
  unfold θ₃
  field_simp

theorem sin_pos_aux {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 2) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

theorem cos_nonneg_aux {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 2) : 0 ≤ Real.cos θ :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1

theorem cos_lt_one_aux {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 2) : Real.cos θ < 1 := by
  have hs := _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.sin_pos_aux h0 h1
  have hc := Real.sin_sq_add_cos_sq θ
  have hc1 := Real.cos_le_one θ
  rcases hc1.lt_or_eq with h | h
  · exact h
  · rw [h] at hc
    nlinarith

theorem sin_θ₁_pos : 0 < Real.sin σ.θ₁ := _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.sin_pos_aux σ.θ₁_pos σ.θ₁_le

theorem sin_θ₂_pos : 0 < Real.sin σ.θ₂ := _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.sin_pos_aux σ.θ₂_pos σ.θ₂_le

theorem sin_θ₃_pos : 0 < Real.sin σ.θ₃ := _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.sin_pos_aux σ.θ₃_pos σ.θ₃_le

theorem cos_θ₁_nonneg : 0 ≤ Real.cos σ.θ₁ := cos_nonneg_aux σ.θ₁_pos σ.θ₁_le

theorem cos_θ₂_nonneg : 0 ≤ Real.cos σ.θ₂ := cos_nonneg_aux σ.θ₂_pos σ.θ₂_le

theorem cos_θ₃_nonneg : 0 ≤ Real.cos σ.θ₃ := cos_nonneg_aux σ.θ₃_pos σ.θ₃_le

theorem sin_θ₁_eq : Real.sin σ.θ₁ = Real.sin σ.θ₂ * Real.cos σ.θ₃ +
    Real.cos σ.θ₂ * Real.sin σ.θ₃ := by
  rw [← Real.sin_add, show σ.θ₁ = Real.pi - (σ.θ₂ + σ.θ₃) by linarith [σ.θ_sum],
    Real.sin_pi_sub]

theorem sin_θ₂_eq : Real.sin σ.θ₂ = Real.sin σ.θ₁ * Real.cos σ.θ₃ +
    Real.cos σ.θ₁ * Real.sin σ.θ₃ := by
  rw [← Real.sin_add, show σ.θ₂ = Real.pi - (σ.θ₁ + σ.θ₃) by linarith [σ.θ_sum],
    Real.sin_pi_sub]

theorem sin_θ₃_eq : Real.sin σ.θ₃ = Real.sin σ.θ₁ * Real.cos σ.θ₂ +
    Real.cos σ.θ₁ * Real.sin σ.θ₂ := by
  rw [← Real.sin_add, show σ.θ₃ = Real.pi - (σ.θ₁ + σ.θ₂) by linarith [σ.θ_sum],
    Real.sin_pi_sub]

def vertexOne : ℂ := (Real.sin σ.θ₂ : ℂ) * exp (σ.θ₃ * I)

def vertexTwo : ℂ := (Real.sin σ.θ₁ : ℂ)

def radOne : ℝ := (Real.sin σ.θ₃ + Real.sin σ.θ₂ - Real.sin σ.θ₁) / 2

def radTwo : ℝ := (Real.sin σ.θ₃ + Real.sin σ.θ₁ - Real.sin σ.θ₂) / 2

def radThree : ℝ := (Real.sin σ.θ₁ + Real.sin σ.θ₂ - Real.sin σ.θ₃) / 2

theorem radOne_pos : 0 < σ.radOne := by
  have h := σ.sin_θ₁_eq
  have h2 := σ.sin_θ₂_pos
  have h3 := σ.sin_θ₃_pos
  have hc2 : 0 < 1 - Real.cos σ.θ₂ := by linarith [cos_lt_one_aux σ.θ₂_pos σ.θ₂_le]
  have hc3 : 0 < 1 - Real.cos σ.θ₃ := by linarith [cos_lt_one_aux σ.θ₃_pos σ.θ₃_le]
  have hkey : Real.sin σ.θ₃ + Real.sin σ.θ₂ - Real.sin σ.θ₁ =
      Real.sin σ.θ₂ * (1 - Real.cos σ.θ₃) + Real.sin σ.θ₃ * (1 - Real.cos σ.θ₂) := by
    rw [h]
    ring
  unfold radOne
  rw [hkey]
  exact div_pos (add_pos (mul_pos h2 hc3) (mul_pos h3 hc2)) (by norm_num)

theorem radTwo_pos : 0 < σ.radTwo := by
  have h := σ.sin_θ₂_eq
  have h1 := σ.sin_θ₁_pos
  have h3 := σ.sin_θ₃_pos
  have hc1 : 0 < 1 - Real.cos σ.θ₁ := by linarith [cos_lt_one_aux σ.θ₁_pos σ.θ₁_le]
  have hc3 : 0 < 1 - Real.cos σ.θ₃ := by linarith [cos_lt_one_aux σ.θ₃_pos σ.θ₃_le]
  have hkey : Real.sin σ.θ₃ + Real.sin σ.θ₁ - Real.sin σ.θ₂ =
      Real.sin σ.θ₁ * (1 - Real.cos σ.θ₃) + Real.sin σ.θ₃ * (1 - Real.cos σ.θ₁) := by
    rw [h]
    ring
  unfold radTwo
  rw [hkey]
  exact div_pos (add_pos (mul_pos h1 hc3) (mul_pos h3 hc1)) (by norm_num)

theorem radThree_pos : 0 < σ.radThree := by
  have h := σ.sin_θ₃_eq
  have h1 := σ.sin_θ₁_pos
  have h2 := σ.sin_θ₂_pos
  have hc1 : 0 < 1 - Real.cos σ.θ₁ := by linarith [cos_lt_one_aux σ.θ₁_pos σ.θ₁_le]
  have hc2 : 0 < 1 - Real.cos σ.θ₂ := by linarith [cos_lt_one_aux σ.θ₂_pos σ.θ₂_le]
  have hkey : Real.sin σ.θ₁ + Real.sin σ.θ₂ - Real.sin σ.θ₃ =
      Real.sin σ.θ₁ * (1 - Real.cos σ.θ₂) + Real.sin σ.θ₂ * (1 - Real.cos σ.θ₁) := by
    rw [h]
    ring
  unfold radThree
  rw [hkey]
  exact div_pos (add_pos (mul_pos h1 hc2) (mul_pos h2 hc1)) (by norm_num)

theorem radOne_add_radTwo : σ.radOne + σ.radTwo = Real.sin σ.θ₃ := by
  unfold radOne radTwo
  ring

theorem radOne_add_radThree : σ.radOne + σ.radThree = Real.sin σ.θ₂ := by
  unfold radOne radThree
  ring

theorem radTwo_add_radThree : σ.radTwo + σ.radThree = Real.sin σ.θ₁ := by
  unfold radTwo radThree
  ring

theorem conj_exp_mul_I (θ : ℝ) : conj (exp (θ * I)) = exp (-(θ * I)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem exp_mul_I_mul_exp_neg (θ : ℝ) : exp (θ * I) * exp (-(θ * I)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem vertexTwo_sub_vertexOne :
    σ.vertexTwo - σ.vertexOne = (Real.sin σ.θ₃ : ℂ) * exp (-((σ.θ₂ : ℂ) * I)) := by
  have h := σ.sin_θ₁_eq
  apply Complex.ext
  · simp only [vertexTwo, vertexOne, sub_re, ofReal_re, mul_re, ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
    rw [show -((σ.θ₂ : ℂ) * I) = ((-σ.θ₂ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    linarith
  · simp only [vertexTwo, vertexOne, sub_im, ofReal_im, mul_im, ofReal_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, zero_sub]
    rw [show -((σ.θ₂ : ℂ) * I) = ((-σ.θ₂ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring

theorem norm_vertexOne : ‖σ.vertexOne‖ = Real.sin σ.θ₂ := by
  rw [vertexOne, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos σ.sin_θ₂_pos]

theorem norm_vertexTwo : ‖σ.vertexTwo‖ = Real.sin σ.θ₁ := by
  rw [vertexTwo, Complex.norm_real, Real.norm_eq_abs, abs_of_pos σ.sin_θ₁_pos]

theorem norm_vertexOne_sub_vertexTwo : ‖σ.vertexOne - σ.vertexTwo‖ = Real.sin σ.θ₃ := by
  rw [← norm_neg, neg_sub, vertexTwo_sub_vertexOne, norm_mul,
    show -((σ.θ₂ : ℂ) * I) = ((-σ.θ₂ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos σ.sin_θ₃_pos]

def rotOne (z : ℂ) : ℂ := -(exp (-((σ.θ₃ : ℂ) * I)) * (z - σ.vertexOne))

def rotTwo (z : ℂ) : ℂ := -(exp ((σ.θ₂ : ℂ) * I) * (z - σ.vertexTwo))

theorem hasDerivAt_rotOne (z : ℂ) : HasDerivAt σ.rotOne (-exp (-((σ.θ₃ : ℂ) * I))) z := by
  have h : HasDerivAt (fun y : ℂ => -(exp (-((σ.θ₃ : ℂ) * I)) * (y - σ.vertexOne)))
      (-(exp (-((σ.θ₃ : ℂ) * I)) * 1)) z :=
    (((hasDerivAt_id' z).sub_const σ.vertexOne).const_mul _).neg
  rw [mul_one] at h
  exact h

theorem hasDerivAt_rotTwo (z : ℂ) : HasDerivAt σ.rotTwo (-exp ((σ.θ₂ : ℂ) * I)) z := by
  have h : HasDerivAt (fun y : ℂ => -(exp ((σ.θ₂ : ℂ) * I) * (y - σ.vertexTwo)))
      (-(exp ((σ.θ₂ : ℂ) * I) * 1)) z :=
    (((hasDerivAt_id' z).sub_const σ.vertexTwo).const_mul _).neg
  rw [mul_one] at h
  exact h

theorem norm_rotOne (z : ℂ) : ‖σ.rotOne z‖ = ‖z - σ.vertexOne‖ := by
  rw [rotOne, norm_neg, norm_mul,
    show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

theorem norm_rotTwo (z : ℂ) : ‖σ.rotTwo z‖ = ‖z - σ.vertexTwo‖ := by
  rw [rotTwo, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

def wallSide : Fin 3 → ℂ → ℝ
  | 0 => fun z => z.im
  | 1 => fun z => (exp ((σ.θ₃ : ℂ) * I) * conj z).im
  | 2 => fun z => (σ.rotTwo z).im

def triangle : Set ℂ := {z | ∀ i, 0 ≤ σ.wallSide i z}

protected def refl : Fin 3 → ℂ → ℂ
  | 0 => fun z => conj z
  | 1 => fun z => exp (2 * (σ.θ₃ : ℂ) * I) * conj z
  | 2 => fun z => σ.vertexTwo + exp (-(2 * (σ.θ₂ : ℂ) * I)) * conj (z - σ.vertexTwo)

theorem exp_two_mul_conj (θ : ℝ) (w : ℂ) :
    conj (exp (2 * (θ : ℂ) * I) * conj w) = exp (-(2 * (θ : ℂ) * I)) * w := by
  rw [map_mul, Complex.conj_conj, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem exp_neg_mul_exp (a : ℂ) (w : ℂ) : exp (-a) * (exp a * w) = w := by
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

theorem conj_vertexOne : conj σ.vertexOne = exp (-(2 * (σ.θ₃ : ℂ) * I)) * σ.vertexOne := by
  rw [vertexOne, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_left_comm,
    ← Complex.exp_add]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem refl_refl (i : Fin 3) (z : ℂ) : σ.refl i (σ.refl i z) = z := by
  fin_cases i
  · simp [EuclidShape.refl]
  · change exp (2 * (σ.θ₃ : ℂ) * I) * conj (exp (2 * (σ.θ₃ : ℂ) * I) * conj z) = z
    rw [exp_two_mul_conj, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_mul]
  · change σ.vertexTwo + exp (-(2 * (σ.θ₂ : ℂ) * I)) *
      conj (σ.vertexTwo + exp (-(2 * (σ.θ₂ : ℂ) * I)) * conj (z - σ.vertexTwo) - σ.vertexTwo) = z
    rw [add_sub_cancel_left, map_mul, Complex.conj_conj, ← Complex.exp_conj, ← mul_assoc,
      ← Complex.exp_add]
    have : -(2 * (σ.θ₂ : ℂ) * I) + conj (-(2 * (σ.θ₂ : ℂ) * I)) = 0 := by
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    rw [this, Complex.exp_zero, one_mul]
    ring

theorem rotTwo_refl_two (z : ℂ) : σ.rotTwo (σ.refl 2 z) = conj (σ.rotTwo z) := by
  change -(exp ((σ.θ₂ : ℂ) * I) * (σ.vertexTwo + exp (-(2 * (σ.θ₂ : ℂ) * I)) *
    conj (z - σ.vertexTwo) - σ.vertexTwo)) = conj (-(exp ((σ.θ₂ : ℂ) * I) * (z - σ.vertexTwo)))
  rw [add_sub_cancel_left, map_neg, map_mul, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
  congr 3
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem rotTwo_refl_zero (z : ℂ) :
    σ.rotTwo (σ.refl 0 z) = exp (2 * (σ.θ₂ : ℂ) * I) * conj (σ.rotTwo z) := by
  change -(exp ((σ.θ₂ : ℂ) * I) * (conj z - σ.vertexTwo)) =
    exp (2 * (σ.θ₂ : ℂ) * I) * conj (-(exp ((σ.θ₂ : ℂ) * I) * (z - σ.vertexTwo)))
  rw [map_neg, map_mul, map_sub, show conj σ.vertexTwo = σ.vertexTwo from Complex.conj_ofReal _, ← Complex.exp_conj, mul_neg, ← mul_assoc,
    ← Complex.exp_add]
  congr 3
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem rotOne_refl_one (z : ℂ) : σ.rotOne (σ.refl 1 z) = conj (σ.rotOne z) := by
  change -(exp (-((σ.θ₃ : ℂ) * I)) * (exp (2 * (σ.θ₃ : ℂ) * I) * conj z - σ.vertexOne)) =
    conj (-(exp (-((σ.θ₃ : ℂ) * I)) * (z - σ.vertexOne)))
  have hv : σ.vertexOne = exp (2 * (σ.θ₃ : ℂ) * I) * conj σ.vertexOne := by
    rw [σ.conj_vertexOne, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_mul]
  rw [map_neg, map_mul, map_sub, ← Complex.exp_conj]
  conv_lhs => rw [hv, ← mul_sub, ← mul_assoc, ← Complex.exp_add]
  congr 3
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem rotOne_refl_two (z : ℂ) :
    σ.rotOne (σ.refl 2 z) = exp (2 * (σ.θ₁ : ℂ) * I) * conj (σ.rotOne z) := by
  have hm := σ.vertexTwo_sub_vertexOne
  have hsum := σ.θ_sum
  have key : σ.refl 2 z - σ.vertexOne = exp (-(2 * (σ.θ₂ : ℂ) * I)) * conj (z - σ.vertexOne) := by
    change σ.vertexTwo + exp (-(2 * (σ.θ₂ : ℂ) * I)) * conj (z - σ.vertexTwo) - σ.vertexOne = _
    have e1 : z - σ.vertexTwo = (z - σ.vertexOne) - (σ.vertexTwo - σ.vertexOne) := by ring
    rw [e1, map_sub, hm, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have e2 : exp (-(2 * (σ.θ₂ : ℂ) * I)) * (((Real.sin σ.θ₃ : ℝ) : ℂ) *
        exp (conj (-((σ.θ₂ : ℂ) * I)))) = ((Real.sin σ.θ₃ : ℝ) : ℂ) * exp (-((σ.θ₂ : ℂ) * I)) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    linear_combination hm - e2
  change -(exp (-((σ.θ₃ : ℂ) * I)) * (σ.refl 2 z - σ.vertexOne)) =
    exp (2 * (σ.θ₁ : ℂ) * I) * conj (-(exp (-((σ.θ₃ : ℂ) * I)) * (z - σ.vertexOne)))
  rw [key, map_neg, map_mul, ← Complex.exp_conj, mul_neg, ← mul_assoc, ← mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  have e3 : -((σ.θ₃ : ℂ) * I) + -(2 * (σ.θ₂ : ℂ) * I) =
      2 * (σ.θ₁ : ℂ) * I + conj (-((σ.θ₃ : ℂ) * I)) + -(2 * (Real.pi : ℂ) * I) := by
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have : (σ.θ₁ : ℂ) = Real.pi - σ.θ₂ - σ.θ₃ := by
      rw [show σ.θ₁ = Real.pi - σ.θ₂ - σ.θ₃ by linarith]
      push_cast
      ring
    rw [this]
    ring
  rw [e3, Complex.exp_add (2 * (σ.θ₁ : ℂ) * I + _), Complex.exp_neg, Complex.exp_two_pi_mul_I,
    inv_one, mul_one]

theorem im_conj_mul (a w : ℂ) : (conj a * conj w).im = -(a * w).im := by
  rw [← map_mul, Complex.conj_im]

theorem wallSide_refl (i : Fin 3) (z : ℂ) : σ.wallSide i (σ.refl i z) = -σ.wallSide i z := by
  fin_cases i
  · simp [wallSide, EuclidShape.refl]
  · change (exp ((σ.θ₃ : ℂ) * I) * conj (exp (2 * (σ.θ₃ : ℂ) * I) * conj z)).im =
      -(exp ((σ.θ₃ : ℂ) * I) * conj z).im
    rw [exp_two_mul_conj, ← mul_assoc, ← Complex.exp_add,
      show (σ.θ₃ : ℂ) * I + -(2 * (σ.θ₃ : ℂ) * I) = conj ((σ.θ₃ : ℂ) * I) by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring,
      Complex.exp_conj, ← Complex.conj_conj z, ← map_mul, Complex.conj_im, Complex.conj_conj]
  · change (σ.rotTwo (σ.refl 2 z)).im = -(σ.rotTwo z).im
    rw [rotTwo_refl_two, Complex.conj_im]

theorem rotTwo_injective : Function.Injective σ.rotTwo := by
  intro a b h
  have h' : exp ((σ.θ₂ : ℂ) * I) * (a - σ.vertexTwo) = exp ((σ.θ₂ : ℂ) * I) * (b - σ.vertexTwo) :=
    neg_injective h
  have := mul_left_cancel₀ (Complex.exp_ne_zero _) h'
  exact sub_left_injective this

theorem refl_of_wallSide_eq_zero {i : Fin 3} {z : ℂ} (hw : σ.wallSide i z = 0) :
    σ.refl i z = z := by
  fin_cases i
  · change conj z = z
    exact Complex.conj_eq_iff_im.2 hw
  · change exp (2 * (σ.θ₃ : ℂ) * I) * conj z = z
    change (exp ((σ.θ₃ : ℂ) * I) * conj z).im = 0 at hw
    have hr := Complex.conj_eq_iff_im.2 hw
    rw [map_mul, Complex.conj_conj, ← Complex.exp_conj] at hr
    have e : exp (2 * (σ.θ₃ : ℂ) * I) = exp ((σ.θ₃ : ℂ) * I) * exp ((σ.θ₃ : ℂ) * I) := by
      rw [← Complex.exp_add]
      ring_nf
    rw [e, mul_assoc, ← hr, ← mul_assoc, ← Complex.exp_add,
      show (σ.θ₃ : ℂ) * I + conj ((σ.θ₃ : ℂ) * I) = 0 by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring,
      Complex.exp_zero, one_mul]
  · apply σ.rotTwo_injective
    change (σ.rotTwo z).im = 0 at hw
    change σ.rotTwo (σ.refl 2 z) = σ.rotTwo z
    rw [rotTwo_refl_two]
    exact Complex.conj_eq_iff_im.2 hw

theorem rotTwo_eq_rotOne (z : ℂ) :
    σ.rotTwo z = -(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z) + (Real.sin σ.θ₃ : ℂ) := by
  have hm := σ.vertexTwo_sub_vertexOne
  have hs := σ.θ_sum
  have e : exp (-((σ.θ₁ : ℂ) * I)) * exp (-((σ.θ₃ : ℂ) * I)) =
      -exp ((σ.θ₂ : ℂ) * I) := by
    rw [← Complex.exp_add, show -((σ.θ₁ : ℂ) * I) + -((σ.θ₃ : ℂ) * I) =
      (σ.θ₂ : ℂ) * I + -(Real.pi * I) by
        rw [show σ.θ₁ = Real.pi - σ.θ₂ - σ.θ₃ by linarith]; push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have e2 : exp ((σ.θ₂ : ℂ) * I) * exp (-((σ.θ₂ : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  unfold rotTwo rotOne
  have : z - σ.vertexTwo = (z - σ.vertexOne) - (σ.vertexTwo - σ.vertexOne) := by ring
  rw [this, hm]
  linear_combination -(z - σ.vertexOne) * e + (Real.sin σ.θ₃ : ℂ) * e2

theorem wallSide_one_eq_im_rotOne (z : ℂ) : σ.wallSide 1 z = (σ.rotOne z).im := by
  have hv : exp (-((σ.θ₃ : ℂ) * I)) * σ.vertexOne = (Real.sin σ.θ₂ : ℂ) := by
    rw [vertexOne, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  change (exp ((σ.θ₃ : ℂ) * I) * conj z).im = _
  rw [rotOne, mul_sub, hv, show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring]
  simp only [neg_im, sub_im, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    conj_re, conj_im, ofReal_im, Real.cos_neg, Real.sin_neg]
  ring

theorem wallSide_two_eq_rotOne (z : ℂ) :
    σ.wallSide 2 z = -(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).im := by
  change (σ.rotTwo z).im = _
  rw [rotTwo_eq_rotOne, add_im, ofReal_im, add_zero, neg_im]

theorem wallSide_zero_eq_rotTwo (z : ℂ) :
    σ.wallSide 0 z = -(exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).im := by
  change z.im = _
  rw [rotTwo, mul_neg, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
    neg_im, neg_neg, sub_im, vertexTwo, ofReal_im, sub_zero]

theorem wallSide_one_eq_rotThree (z : ℂ) :
    σ.wallSide 1 z = -(exp (-((σ.θ₃ : ℂ) * I)) * z).im := by
  rw [wallSide_one_eq_im_rotOne, rotOne, mul_sub, neg_sub, sub_im, vertexOne, mul_left_comm,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, ofReal_im, zero_sub]

theorem norm_refl_sub (i : Fin 3) (z w : ℂ) (hw : σ.wallSide i w = 0) :
    ‖σ.refl i z - w‖ = ‖z - w‖ := by
  have hfix := σ.refl_of_wallSide_eq_zero hw
  fin_cases i
  · change ‖conj z - w‖ = _
    change conj w = w at hfix
    rw [← hfix, ← map_sub, Complex.norm_conj, hfix]
  · change exp (2 * (σ.θ₃ : ℂ) * I) * conj w = w at hfix
    change ‖exp (2 * (σ.θ₃ : ℂ) * I) * conj z - w‖ = _
    conv_lhs => rw [← hfix, ← mul_sub, ← map_sub, norm_mul, Complex.norm_conj]
    rw [show 2 * (σ.θ₃ : ℂ) * I = ((2 * σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
      one_mul]
  · change σ.vertexTwo + exp (-(2 * (σ.θ₂ : ℂ) * I)) * conj (w - σ.vertexTwo) = w at hfix
    change ‖σ.vertexTwo + exp (-(2 * (σ.θ₂ : ℂ) * I)) * conj (z - σ.vertexTwo) - w‖ = _
    conv_lhs => rw [← hfix]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← map_sub, norm_mul, Complex.norm_conj,
      show -(2 * (σ.θ₂ : ℂ) * I) = ((-(2 * σ.θ₂) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
    congr 1
    ring

theorem wallSide_zero_vertexTwo : σ.wallSide 0 σ.vertexTwo = 0 := by
  simp [wallSide, vertexTwo]

theorem wallSide_zero_zero : σ.wallSide 0 0 = 0 := by
  simp [wallSide]

theorem wallSide_one_zero : σ.wallSide 1 0 = 0 := by
  simp [wallSide]

theorem rotOne_vertexOne : σ.rotOne σ.vertexOne = 0 := by
  simp [rotOne]

theorem rotTwo_vertexTwo : σ.rotTwo σ.vertexTwo = 0 := by
  simp [rotTwo]

theorem rotTwo_vertexOne : σ.rotTwo σ.vertexOne = (Real.sin σ.θ₃ : ℂ) := by
  rw [rotTwo_eq_rotOne, rotOne_vertexOne, mul_zero, neg_zero, zero_add]

theorem wallSide_one_vertexOne : σ.wallSide 1 σ.vertexOne = 0 := by
  rw [wallSide_one_eq_im_rotOne, rotOne_vertexOne, zero_im]

theorem wallSide_two_vertexOne : σ.wallSide 2 σ.vertexOne = 0 := by
  change (σ.rotTwo σ.vertexOne).im = 0
  rw [rotTwo_vertexOne, ofReal_im]

theorem wallSide_two_vertexTwo : σ.wallSide 2 σ.vertexTwo = 0 := by
  change (σ.rotTwo σ.vertexTwo).im = 0
  rw [rotTwo_vertexTwo, zero_im]

theorem ne_of_interior {z : ℂ} (hpos : ∀ i, 0 < σ.wallSide i z) :
    z ≠ 0 ∧ z ≠ σ.vertexOne ∧ z ≠ σ.vertexTwo := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := hpos 0
    rw [σ.wallSide_zero_zero] at this
    exact lt_irrefl 0 this
  · have := hpos 2
    rw [σ.wallSide_two_vertexOne] at this
    exact lt_irrefl 0 this
  · have := hpos 2
    rw [σ.wallSide_two_vertexTwo] at this
    exact lt_irrefl 0 this

theorem exp_pow_eq_one {θ : ℝ} {p : ℕ} (h : θ * p = Real.pi) :
    exp (2 * (θ : ℂ) * I) ^ p = 1 := by
  rw [← Complex.exp_nat_mul, show (p : ℂ) * (2 * (θ : ℂ) * I) = 2 * ((θ * p : ℝ) : ℂ) * I by
    push_cast; ring, h, Complex.exp_two_pi_mul_I]

theorem segment_identity {r μ ℓ X Y : ℝ} (hr : r ^ 2 = X ^ 2 + Y ^ 2)
    (hμ : μ ^ 2 = (X - ℓ) ^ 2 + Y ^ 2) (h1 : 0 < r + X) (h2 : 0 < μ + (ℓ - X)) :
    r + μ - ℓ = Y ^ 2 * (1 / (r + X) + 1 / (μ + (ℓ - X))) := by
  have e1 : r - X = Y ^ 2 / (r + X) := by
    rw [eq_div_iff h1.ne']
    nlinarith
  have e2 : μ - (ℓ - X) = Y ^ 2 / (μ + (ℓ - X)) := by
    rw [eq_div_iff h2.ne']
    nlinarith
  have : r + μ - ℓ = (r - X) + (μ - (ℓ - X)) := by ring
  rw [this, e1, e2]
  ring

theorem wallSide_zero_apply (z : ℂ) : σ.wallSide 0 z = z.im := rfl

theorem wallSide_one_apply (z : ℂ) :
    σ.wallSide 1 z = Real.sin σ.θ₃ * z.re - Real.cos σ.θ₃ * z.im := by
  change (exp ((σ.θ₃ : ℂ) * I) * conj z).im = _
  simp only [mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, conj_re, conj_im]
  ring

theorem wallSide_two_apply (z : ℂ) : σ.wallSide 2 z =
    Real.sin σ.θ₁ * Real.sin σ.θ₂ - Real.sin σ.θ₂ * z.re - Real.cos σ.θ₂ * z.im := by
  change (σ.rotTwo z).im = _
  simp only [rotTwo, neg_im, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    sub_re, sub_im, vertexTwo, ofReal_re, ofReal_im]
  ring

def baryOne (z : ℂ) : ℝ := σ.wallSide 0 z / (Real.sin σ.θ₂ * Real.sin σ.θ₃)

def baryTwo (z : ℂ) : ℝ := σ.wallSide 1 z / (Real.sin σ.θ₁ * Real.sin σ.θ₃)

def baryThree (z : ℂ) : ℝ := σ.wallSide 2 z / (Real.sin σ.θ₁ * Real.sin σ.θ₂)

theorem bary_sum (z : ℂ) : σ.baryOne z + σ.baryTwo z + σ.baryThree z = 1 := by
  have h1 := σ.sin_θ₁_pos
  have h2 := σ.sin_θ₂_pos
  have h3 := σ.sin_θ₃_pos
  have he := σ.sin_θ₁_eq
  rw [baryOne, baryTwo, baryThree, wallSide_zero_apply, wallSide_one_apply, wallSide_two_apply]
  field_simp
  linear_combination z.im * he

theorem eq_bary (z : ℂ) :
    z = (σ.baryTwo z : ℂ) * σ.vertexTwo + (σ.baryOne z : ℂ) * σ.vertexOne := by
  have h1 := σ.sin_θ₁_pos
  have h2 := σ.sin_θ₂_pos
  have h3 := σ.sin_θ₃_pos
  apply Complex.ext
  · simp only [add_re, mul_re, ofReal_re, ofReal_im, vertexTwo, vertexOne,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, mul_im]
    rw [baryOne, baryTwo, wallSide_zero_apply, wallSide_one_apply]
    field_simp
    ring
  · simp only [add_im, mul_im, ofReal_re, ofReal_im, vertexTwo, vertexOne,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, mul_re,
      zero_add, mul_zero, sub_zero]
    rw [baryOne, wallSide_zero_apply]
    field_simp

theorem bary_nonneg {z : ℂ} (hz : z ∈ σ.triangle) :
    0 ≤ σ.baryOne z ∧ 0 ≤ σ.baryTwo z ∧ 0 ≤ σ.baryThree z := by
  have h1 := σ.sin_θ₁_pos
  have h2 := σ.sin_θ₂_pos
  have h3 := σ.sin_θ₃_pos
  refine ⟨div_nonneg (hz 0) (by positivity), div_nonneg (hz 1) (by positivity),
    div_nonneg (hz 2) (by positivity)⟩

theorem norm_le_one_of_mem {z : ℂ} (hz : z ∈ σ.triangle) : ‖z‖ ≤ 1 := by
  obtain ⟨b1, b2, b3⟩ := σ.bary_nonneg hz
  have hs := σ.bary_sum z
  rw [σ.eq_bary z]
  calc ‖(σ.baryTwo z : ℂ) * σ.vertexTwo + (σ.baryOne z : ℂ) * σ.vertexOne‖
      ≤ ‖(σ.baryTwo z : ℂ) * σ.vertexTwo‖ + ‖(σ.baryOne z : ℂ) * σ.vertexOne‖ := norm_add_le _ _
    _ = σ.baryTwo z * Real.sin σ.θ₁ + σ.baryOne z * Real.sin σ.θ₂ := by
        rw [norm_mul, norm_mul, norm_vertexOne, norm_vertexTwo, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg b1,
          abs_of_nonneg b2]
    _ ≤ 1 := by
        nlinarith [Real.sin_le_one σ.θ₁, Real.sin_le_one σ.θ₂]

theorem sub_vertexOne_eq_bary (z : ℂ) : z - σ.vertexOne =
    (σ.baryTwo z : ℂ) * (σ.vertexTwo - σ.vertexOne) + (σ.baryThree z : ℂ) * (0 - σ.vertexOne) := by
  have hs := σ.bary_sum z
  have hs' : (σ.baryThree z : ℂ) = 1 - σ.baryOne z - σ.baryTwo z := by
    rw [show σ.baryThree z = 1 - σ.baryOne z - σ.baryTwo z by linarith]
    push_cast
    ring
  conv_lhs => rw [σ.eq_bary z]
  rw [hs']
  ring

theorem sub_vertexTwo_eq_bary (z : ℂ) : z - σ.vertexTwo =
    (σ.baryOne z : ℂ) * (σ.vertexOne - σ.vertexTwo) + (σ.baryThree z : ℂ) * (0 - σ.vertexTwo) := by
  have hs := σ.bary_sum z
  have hs' : (σ.baryThree z : ℂ) = 1 - σ.baryOne z - σ.baryTwo z := by
    rw [show σ.baryThree z = 1 - σ.baryOne z - σ.baryTwo z by linarith]
    push_cast
    ring
  conv_lhs => rw [σ.eq_bary z]
  rw [hs']
  ring

theorem norm_sub_vertexOne_le {z : ℂ} (hz : z ∈ σ.triangle) : ‖z - σ.vertexOne‖ ≤ 1 := by
  obtain ⟨b1, b2, b3⟩ := σ.bary_nonneg hz
  have hs := σ.bary_sum z
  rw [σ.sub_vertexOne_eq_bary z]
  calc _ ≤ ‖(σ.baryTwo z : ℂ) * (σ.vertexTwo - σ.vertexOne)‖ +
        ‖(σ.baryThree z : ℂ) * (0 - σ.vertexOne)‖ := norm_add_le _ _
    _ = σ.baryTwo z * Real.sin σ.θ₃ + σ.baryThree z * Real.sin σ.θ₂ := by
        rw [norm_mul, norm_mul, ← norm_neg (σ.vertexTwo - σ.vertexOne), neg_sub,
          norm_vertexOne_sub_vertexTwo, zero_sub, norm_neg, norm_vertexOne, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg b2,
          abs_of_nonneg b3]
    _ ≤ 1 := by nlinarith [Real.sin_le_one σ.θ₃, Real.sin_le_one σ.θ₂]

theorem norm_sub_vertexTwo_le {z : ℂ} (hz : z ∈ σ.triangle) : ‖z - σ.vertexTwo‖ ≤ 1 := by
  obtain ⟨b1, b2, b3⟩ := σ.bary_nonneg hz
  have hs := σ.bary_sum z
  rw [σ.sub_vertexTwo_eq_bary z]
  calc _ ≤ ‖(σ.baryOne z : ℂ) * (σ.vertexOne - σ.vertexTwo)‖ +
        ‖(σ.baryThree z : ℂ) * (0 - σ.vertexTwo)‖ := norm_add_le _ _
    _ = σ.baryOne z * Real.sin σ.θ₃ + σ.baryThree z * Real.sin σ.θ₁ := by
        rw [norm_mul, norm_mul, norm_vertexOne_sub_vertexTwo, zero_sub, norm_neg, norm_vertexTwo,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg b1, abs_of_nonneg b3]
    _ ≤ 1 := by nlinarith [Real.sin_le_one σ.θ₃, Real.sin_le_one σ.θ₁]

theorem re_mem {z : ℂ} (hz : z ∈ σ.triangle) : 0 ≤ z.re ∧ z.re ≤ Real.sin σ.θ₁ := by
  obtain ⟨b1, b2, b3⟩ := σ.bary_nonneg hz
  have hs := σ.bary_sum z
  have he := σ.sin_θ₁_eq
  have hc := cos_nonneg_aux σ.θ₂_pos σ.θ₂_le
  have hz' : z.re =
      σ.baryTwo z * Real.sin σ.θ₁ + σ.baryOne z * (Real.sin σ.θ₂ * Real.cos σ.θ₃) := by
    conv_lhs => rw [σ.eq_bary z]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, vertexTwo, vertexOne,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  have h1 := σ.sin_θ₁_pos
  have h2 := σ.sin_θ₂_pos
  have h3 := σ.sin_θ₃_pos
  have hc3 := σ.cos_θ₃_nonneg
  have k1 := mul_nonneg b2 h1.le
  have k2 := mul_nonneg b1 (mul_nonneg h2.le hc3)
  have k3 := mul_nonneg b1 (mul_nonneg hc h3.le)
  have k4 := mul_nonneg b3 h1.le
  constructor
  · rw [hz']
    linarith
  · rw [hz']
    nlinarith

theorem re_rotThree_mem {z : ℂ} (hz : z ∈ σ.triangle) :
    0 ≤ (exp (-((σ.θ₃ : ℂ) * I)) * z).re ∧
      (exp (-((σ.θ₃ : ℂ) * I)) * z).re ≤ Real.sin σ.θ₂ := by
  obtain ⟨b1, b2, b3⟩ := σ.bary_nonneg hz
  have hs := σ.bary_sum z
  have he := σ.sin_θ₂_eq
  have h1 := σ.sin_θ₁_pos
  have h2 := σ.sin_θ₂_pos
  have h3 := σ.sin_θ₃_pos
  have hc1 := σ.cos_θ₁_nonneg
  have hc3 := σ.cos_θ₃_nonneg
  have hz' : (exp (-((σ.θ₃ : ℂ) * I)) * z).re =
      σ.baryTwo z * (Real.sin σ.θ₁ * Real.cos σ.θ₃) + σ.baryOne z * Real.sin σ.θ₂ := by
    conv_lhs => rw [σ.eq_bary z]
    rw [mul_add, mul_left_comm, mul_left_comm _ _ σ.vertexOne, vertexOne, mul_left_comm _ _
      (exp ((σ.θ₃ : ℂ) * I)), ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one,
      show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, vertexTwo, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, mul_zero, sub_zero, zero_mul]
    ring
  have k1 := mul_nonneg b2 (mul_nonneg h1.le hc3)
  have k2 := mul_nonneg b1 h2.le
  have k3 := mul_nonneg b2 (mul_nonneg hc1 h3.le)
  have k4 := mul_nonneg b3 h2.le
  constructor
  · rw [hz']
    linarith
  · rw [hz']
    nlinarith

theorem re_rotTwo_mem {z : ℂ} (hz : z ∈ σ.triangle) :
    0 ≤ (σ.rotTwo z).re ∧ (σ.rotTwo z).re ≤ Real.sin σ.θ₃ := by
  obtain ⟨b1, b2, b3⟩ := σ.bary_nonneg hz
  have hs := σ.bary_sum z
  have he := σ.sin_θ₃_eq
  have h1 := σ.sin_θ₁_pos
  have h2 := σ.sin_θ₂_pos
  have h3 := σ.sin_θ₃_pos
  have hc1 := σ.cos_θ₁_nonneg
  have hc2 := σ.cos_θ₂_nonneg
  have hm := σ.vertexTwo_sub_vertexOne
  have hz' : (σ.rotTwo z).re =
      σ.baryOne z * Real.sin σ.θ₃ + σ.baryThree z * (Real.sin σ.θ₁ * Real.cos σ.θ₂) := by
    have e : σ.rotTwo z = (σ.baryOne z : ℂ) * (Real.sin σ.θ₃ : ℂ) +
        (σ.baryThree z : ℂ) * (exp ((σ.θ₂ : ℂ) * I) * σ.vertexTwo) := by
      rw [rotTwo, σ.sub_vertexTwo_eq_bary z, ← neg_sub σ.vertexTwo σ.vertexOne, hm]
      have e2 : exp ((σ.θ₂ : ℂ) * I) * exp (-((σ.θ₂ : ℂ) * I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      linear_combination (σ.baryOne z : ℂ) * (Real.sin σ.θ₃ : ℂ) * e2
    rw [e]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, vertexTwo, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_zero, sub_zero, zero_mul, mul_im]
    ring
  have k1 := mul_nonneg b1 h3.le
  have k2 := mul_nonneg b3 (mul_nonneg h1.le hc2)
  have k3 := mul_nonneg b3 (mul_nonneg hc1 h2.le)
  have k4 := mul_nonneg b2 h3.le
  constructor
  · rw [hz']
    linarith
  · rw [hz']
    nlinarith


theorem pos_aux {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by linarith

theorem zero_mem_triangle : (0 : ℂ) ∈ σ.triangle := by
  intro i
  fin_cases i
  · exact σ.wallSide_zero_zero.ge
  · exact σ.wallSide_one_zero.ge
  · change 0 ≤ σ.wallSide 2 0
    rw [wallSide_two_apply]
    simp only [zero_re, zero_im, mul_zero, sub_zero]
    exact (mul_pos σ.sin_θ₁_pos σ.sin_θ₂_pos).le

theorem vertexOne_mem_triangle : σ.vertexOne ∈ σ.triangle := by
  intro i
  fin_cases i
  · change 0 ≤ σ.vertexOne.im
    simp only [vertexOne, mul_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    exact (mul_pos σ.sin_θ₂_pos σ.sin_θ₃_pos).le
  · exact σ.wallSide_one_vertexOne.ge
  · exact σ.wallSide_two_vertexOne.ge

theorem vertexTwo_mem_triangle : σ.vertexTwo ∈ σ.triangle := by
  intro i
  fin_cases i
  · exact σ.wallSide_zero_vertexTwo.ge
  · change 0 ≤ σ.wallSide 1 σ.vertexTwo
    rw [wallSide_one_apply]
    simp only [vertexTwo, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact (mul_pos σ.sin_θ₃_pos σ.sin_θ₁_pos).le
  · exact σ.wallSide_two_vertexTwo.ge

def shape236 : EuclidShape where
  p₁ := 2
  p₂ := 3
  p₃ := 6
  two_le_p₁ := le_rfl
  two_le_p₂ := by norm_num
  two_le_p₃ := by norm_num
  sum_inv := by norm_num

def shape244 : EuclidShape where
  p₁ := 2
  p₂ := 4
  p₃ := 4
  two_le_p₁ := le_rfl
  two_le_p₂ := by norm_num
  two_le_p₃ := by norm_num
  sum_inv := by norm_num

def shape333 : EuclidShape where
  p₁ := 3
  p₂ := 3
  p₃ := 3
  two_le_p₁ := by norm_num
  two_le_p₂ := by norm_num
  two_le_p₃ := by norm_num
  sum_inv := by norm_num

theorem orders_mem :
    (σ.p₁, σ.p₂, σ.p₃) ∈ ({(2, 3, 6), (2, 6, 3), (3, 2, 6), (3, 6, 2), (6, 2, 3), (6, 3, 2),
      (2, 4, 4), (4, 2, 4), (4, 4, 2), (3, 3, 3)} : Finset (ℕ × ℕ × ℕ)) := by
  have hQ : (1 : ℚ) / σ.p₁ + 1 / σ.p₂ + 1 / σ.p₃ = 1 := by
    apply (Rat.cast_injective (α := ℝ))
    push_cast
    exact σ.sum_inv
  exact three_reciprocals_eq_one σ.two_le_p₁ σ.two_le_p₂ σ.two_le_p₃ hQ

theorem half_le_sin_θ₁ : 1 / 2 ≤ Real.sin σ.θ₁ := by
  have hp6 : σ.p₁ ≤ 6 := by
    have h := σ.orders_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  exact Analysis.Real.half_le_sin_pi_div σ.two_le_p₁ hp6

theorem half_le_sin_θ₂ : 1 / 2 ≤ Real.sin σ.θ₂ := by
  have hp6 : σ.p₂ ≤ 6 := by
    have h := σ.orders_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  exact Analysis.Real.half_le_sin_pi_div σ.two_le_p₂ hp6

theorem order_le_six {a b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (e : b * c + a * c + a * b = a * b * c) : a ≤ 6 := by
  by_cases ha1 : a ≤ 1
  · omega
  have ha : 2 ≤ a := by omega
  have ha0 : (a : ℚ) ≠ 0 := by positivity
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hc0 : (c : ℚ) ≠ 0 := by positivity
  have hcast : (a : ℚ) * b * c = (b : ℚ) * c + a * c + a * b := by
    exact_mod_cast e.symm
  have hQ : (1 : ℚ) / a + 1 / b + 1 / c = 1 := by
    field_simp [ha0, hb0, hc0]
    rw [show ((b : ℚ) + a) * c + a * b = (b : ℚ) * c + a * c + a * b by ring]
    exact hcast.symm
  have hmem := three_reciprocals_eq_one ha hb hc hQ
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨h1, -, -⟩ := h <;> omega

theorem orders_nat_eq : σ.p₂ * σ.p₃ + σ.p₁ * σ.p₃ + σ.p₁ * σ.p₂ = σ.p₁ * σ.p₂ * σ.p₃ := by
  have hQ : (1 : ℚ) / σ.p₁ + 1 / σ.p₂ + 1 / σ.p₃ = 1 := by
    apply (Rat.cast_injective (α := ℝ))
    push_cast
    exact σ.sum_inv
  have hmem := three_reciprocals_eq_one σ.two_le_p₁ σ.two_le_p₂ σ.two_le_p₃ hQ
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h
  all_goals
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1, h2, h3]
    try norm_num

theorem vertexOne_re : σ.vertexOne.re = Real.sin σ.θ₂ * Real.cos σ.θ₃ := by
  simp only [vertexOne, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]

theorem vertexOne_im : σ.vertexOne.im = Real.sin σ.θ₂ * Real.sin σ.θ₃ := by
  simp only [vertexOne, mul_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

theorem rotOne_smul_vertexOne {σ : EuclidShape} (t : ℝ) :
    σ.rotOne ((t : ℂ) * σ.vertexOne) = (((1 - t) * Real.sin σ.θ₂ : ℝ) : ℂ) := by
  rw [rotOne, vertexOne]
  have e : exp (-((σ.θ₃ : ℂ) * I)) * exp ((σ.θ₃ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [ofReal_mul, ofReal_sub, ofReal_one]
  linear_combination (((1 : ℂ) - t) * ((Real.sin σ.θ₂ : ℝ) : ℂ)) * e

theorem rot_smul_vertexOne {σ : EuclidShape} (t : ℝ) :
    exp (-((σ.θ₃ : ℂ) * I)) * ((t : ℂ) * σ.vertexOne) = ((t * Real.sin σ.θ₂ : ℝ) : ℂ) := by
  rw [vertexOne]
  have e : exp (-((σ.θ₃ : ℂ) * I)) * exp ((σ.θ₃ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [ofReal_mul]
  linear_combination ((t : ℂ) * ((Real.sin σ.θ₂ : ℝ) : ℂ)) * e

theorem rotTwo_smul_vertexTwo {σ : EuclidShape} (t : ℝ) :
    exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo ((t : ℂ) * σ.vertexTwo) =
      (((1 - t) * Real.sin σ.θ₁ : ℝ) : ℂ) := by
  rw [rotTwo, vertexTwo]
  have e : exp (-((σ.θ₂ : ℂ) * I)) * exp ((σ.θ₂ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [ofReal_mul, ofReal_sub, ofReal_one]
  linear_combination (((1 : ℂ) - t) * ((Real.sin σ.θ₁ : ℝ) : ℂ)) * e

theorem rotTwo_segTwo {σ : EuclidShape} (t : ℝ) :
    σ.rotTwo (σ.vertexTwo + (t : ℂ) * (σ.vertexOne - σ.vertexTwo)) =
      ((t * Real.sin σ.θ₃ : ℝ) : ℂ) := by
  rw [rotTwo, add_sub_cancel_left, ← neg_sub σ.vertexTwo σ.vertexOne,
    σ.vertexTwo_sub_vertexOne]
  have e : exp ((σ.θ₂ : ℂ) * I) * exp (-((σ.θ₂ : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [ofReal_mul]
  linear_combination ((t : ℂ) * ((Real.sin σ.θ₃ : ℝ) : ℂ)) * e

theorem rot_rotOne_segTwo {σ : EuclidShape} (t : ℝ) :
    exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne (σ.vertexTwo + (t : ℂ) * (σ.vertexOne - σ.vertexTwo)) =
      (((1 - t) * Real.sin σ.θ₃ : ℝ) : ℂ) := by
  have hz : σ.vertexTwo + (t : ℂ) * (σ.vertexOne - σ.vertexTwo) =
      σ.vertexOne + ((1 - t : ℝ) : ℂ) * (σ.vertexTwo - σ.vertexOne) := by push_cast; ring
  have hseg : σ.rotOne (σ.vertexOne + ((1 - t : ℝ) : ℂ) * (σ.vertexTwo - σ.vertexOne)) =
      (((1 - t) * Real.sin σ.θ₃ : ℝ) : ℂ) * exp ((σ.θ₁ : ℂ) * I) := by
    rw [rotOne, add_sub_cancel_left, σ.vertexTwo_sub_vertexOne]
    have hs := σ.θ_sum
    have e : exp (-((σ.θ₃ : ℂ) * I)) * exp (-((σ.θ₂ : ℂ) * I)) = -exp ((σ.θ₁ : ℂ) * I) := by
      rw [← Complex.exp_add, show -((σ.θ₃ : ℂ) * I) + -((σ.θ₂ : ℂ) * I) =
        (σ.θ₁ : ℂ) * I + -(Real.pi * I) by
          rw [show σ.θ₁ = Real.pi - σ.θ₂ - σ.θ₃ by linarith]; push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    rw [ofReal_mul]
    linear_combination (-(((1 - t : ℝ) : ℂ) * ((Real.sin σ.θ₃ : ℝ) : ℂ))) * e
  rw [hz, hseg]
  have e : exp (-((σ.θ₁ : ℂ) * I)) * exp ((σ.θ₁ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination ((((1 - t) * Real.sin σ.θ₃ : ℝ)) : ℂ) * e

theorem rotTwo_ne_zero_of_conj (σ : EuclidShape) {z : ℂ} (h : σ.rotTwo (conj z) ≠ 0) :
    σ.rotTwo z ≠ 0 := by
  intro h0
  apply h
  change σ.rotTwo (σ.refl 0 z) = 0
  rw [σ.rotTwo_refl_zero, h0, map_zero, mul_zero]

theorem rotOne_eq_zero_iff (σ : EuclidShape) {z : ℂ} : σ.rotOne z = 0 ↔ z = σ.vertexOne := by
  constructor
  · intro h
    rw [rotOne, neg_eq_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (Complex.exp_ne_zero _)
    · exact sub_eq_zero.mp h
  · rintro rfl; exact σ.rotOne_vertexOne

theorem rotTwo_eq_zero_iff (σ : EuclidShape) {z : ℂ} : σ.rotTwo z = 0 ↔ z = σ.vertexTwo := by
  constructor
  · intro h
    rw [rotTwo, neg_eq_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (Complex.exp_ne_zero _)
    · exact sub_eq_zero.mp h
  · rintro rfl; exact σ.rotTwo_vertexTwo

private theorem arg_exp_mul_of_mem {θ : ℝ} {w : ℂ} (hw : w ≠ 0) (h1 : -Real.pi < θ + arg w)
    (h2 : θ + arg w ≤ Real.pi) : arg (exp (θ * I) * w) = θ + arg w := by
  have hw' := Complex.norm_mul_exp_arg_mul_I w
  have e : exp (θ * I) * w = (‖w‖ : ℂ) * exp (((θ + arg w : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← hw']
    push_cast
    rw [add_mul, exp_add]
    ring
  rw [e, Complex.arg_real_mul _ (norm_pos_iff.mpr hw), Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩]

theorem arg_mem_Icc_of_sides {w : ℂ} {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi / 2)
    (hw : w ≠ 0) (h1 : 0 ≤ w.im) (h2 : (exp (-((θ : ℂ) * I)) * w).im ≤ 0) :
    0 ≤ arg w ∧ arg w ≤ θ := by
  refine ⟨arg_nonneg_iff.mpr h1, ?_⟩
  by_contra hlt
  push Not at hlt
  have hπ := arg_le_pi w
  have heq : arg (exp ((-θ : ℝ) * I) * w) = -θ + arg w :=
    arg_exp_mul_of_mem hw (by linarith [Real.pi_pos]) (by linarith)
  have hexp : exp (((-θ : ℝ) : ℂ) * I) = exp (-((θ : ℂ) * I)) := by
    congr 1; push_cast; ring
  rw [hexp] at heq
  have hne : exp (-((θ : ℂ) * I)) * w ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hw
  have hsin := Complex.sin_arg (exp (-((θ : ℂ) * I)) * w)
  rw [heq] at hsin
  have hpos : 0 < Real.sin (-θ + arg w) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [hsin] at hpos
  have hn : 0 < ‖exp (-((θ : ℂ) * I)) * w‖ := norm_pos_iff.mpr hne
  have := (div_pos_iff_of_pos_right hn).mp hpos
  linarith

theorem triangle_sector_one {σ : EuclidShape} {z : ℂ} (hz : z ∈ σ.triangle) (h1 : z ≠ σ.vertexOne) :
    σ.rotOne z ≠ 0 ∧ -(σ.θ₁ / 2) < arg (σ.rotOne z) ∧ arg (σ.rotOne z) < 3 * σ.θ₁ / 2 := by
  have hne : σ.rotOne z ≠ 0 := by
    intro h
    apply h1
    rw [rotOne, neg_eq_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (Complex.exp_ne_zero _)
    · exact sub_eq_zero.mp h
  have a := hz 1
  have b := hz 2
  rw [σ.wallSide_one_eq_im_rotOne] at a
  rw [σ.wallSide_two_eq_rotOne] at b
  obtain ⟨c1, c2⟩ := arg_mem_Icc_of_sides σ.θ₁_pos σ.θ₁_le hne a (by linarith)
  exact ⟨hne, by linarith only [c1, σ.θ₁_pos], by linarith only [c2, σ.θ₁_pos]⟩

theorem triangle_sector_two {σ : EuclidShape} {z : ℂ} (hz : z ∈ σ.triangle) (h2 : z ≠ σ.vertexTwo) :
    σ.rotTwo z ≠ 0 ∧ -(σ.θ₂ / 2) < arg (σ.rotTwo z) ∧ arg (σ.rotTwo z) < 3 * σ.θ₂ / 2 := by
  have hne : σ.rotTwo z ≠ 0 := by
    intro h
    apply h2
    rw [rotTwo, neg_eq_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (Complex.exp_ne_zero _)
    · exact sub_eq_zero.mp h
  have a : 0 ≤ (σ.rotTwo z).im := hz 2
  have b := hz 0
  rw [σ.wallSide_zero_eq_rotTwo] at b
  obtain ⟨c1, c2⟩ := arg_mem_Icc_of_sides σ.θ₂_pos σ.θ₂_le hne a (by linarith)
  exact ⟨hne, by linarith only [c1, σ.θ₂_pos], by linarith only [c2, σ.θ₂_pos]⟩

theorem triangle_sector_three {σ : EuclidShape} {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ 0) :
    z ≠ 0 ∧ -(σ.θ₃ / 2) < arg z ∧ arg z < 3 * σ.θ₃ / 2 := by
  have a : 0 ≤ z.im := hz 0
  have b := hz 1
  rw [σ.wallSide_one_eq_rotThree] at b
  obtain ⟨c1, c2⟩ := arg_mem_Icc_of_sides σ.θ₃_pos σ.θ₃_le h0 a (by linarith)
  exact ⟨h0, by linarith only [c1, σ.θ₃_pos], by linarith only [c2, σ.θ₃_pos]⟩

theorem hasDerivAt_wallSide_zero_curve {γ : ℝ → ℂ} {V : ℂ} (hγ : HasDerivAt γ V 0) :
    HasDerivAt (fun t => σ.wallSide 0 (γ t)) V.im 0 := by
  have h : HasDerivAt (fun t => (γ t).im) V.im 0 := by
    refine (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    simp
  exact h

theorem hasDerivAt_wallSide_one_curve {γ : ℝ → ℂ} {V : ℂ} (hγ : HasDerivAt γ V 0) :
    HasDerivAt (fun t => σ.wallSide 1 (γ t))
      (Real.sin σ.θ₃ * V.re - Real.cos σ.θ₃ * V.im) 0 := by
  have hre : HasDerivAt (fun t => (γ t).re) V.re 0 := by
    refine (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    simp
  have him : HasDerivAt (fun t => (γ t).im) V.im 0 := by
    refine (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    simp
  have e : (fun t => σ.wallSide 1 (γ t)) =
      fun t => Real.sin σ.θ₃ * (γ t).re - Real.cos σ.θ₃ * (γ t).im := by
    funext t
    rw [wallSide_one_apply]
  rw [e]
  exact (hre.const_mul _).sub (him.const_mul _)

theorem vertexTwo_im : σ.vertexTwo.im = 0 := by
  simp only [vertexTwo, ofReal_im]

theorem inner_circOne_zero (z : ℂ) :
    z.re * ((z - σ.vertexOne) * I).re + z.im * ((z - σ.vertexOne) * I).im =
      Real.sin σ.θ₂ * σ.wallSide 1 z := by
  rw [wallSide_one_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, σ.vertexOne_re, σ.vertexOne_im]
  ring

theorem inner_circOne_two (z : ℂ) :
    (z - σ.vertexTwo).re * ((z - σ.vertexOne) * I).re +
      (z - σ.vertexTwo).im * ((z - σ.vertexOne) * I).im = -(Real.sin σ.θ₃ * σ.wallSide 2 z) := by
  have he := σ.sin_θ₁_eq
  rw [wallSide_two_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, σ.vertexOne_re, σ.vertexOne_im,
    show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _, σ.vertexTwo_im]
  linear_combination z.im * he

theorem inner_circTwo_zero (z : ℂ) :
    z.re * ((z - σ.vertexTwo) * I).re + z.im * ((z - σ.vertexTwo) * I).im =
      -(Real.sin σ.θ₁ * σ.wallSide 0 z) := by
  rw [wallSide_zero_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _, σ.vertexTwo_im]
  ring

theorem inner_circTwo_one (z : ℂ) :
    (z - σ.vertexOne).re * ((z - σ.vertexTwo) * I).re +
      (z - σ.vertexOne).im * ((z - σ.vertexTwo) * I).im = Real.sin σ.θ₃ * σ.wallSide 2 z := by
  have he := σ.sin_θ₁_eq
  rw [wallSide_two_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, σ.vertexOne_re, σ.vertexOne_im,
    show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _, σ.vertexTwo_im]
  linear_combination (-(z.im)) * he

theorem norm_sub_vertexOne_eq_rotTwo (z : ℂ) :
    ‖z - σ.vertexOne‖ = ‖(Real.sin σ.θ₃ : ℂ) - σ.rotTwo z‖ := by
  have hm := σ.vertexTwo_sub_vertexOne
  have e : (Real.sin σ.θ₃ : ℂ) - σ.rotTwo z = exp ((σ.θ₂ : ℂ) * I) * (z - σ.vertexOne) := by
    rw [rotTwo, show z - σ.vertexTwo = (z - σ.vertexOne) - (σ.vertexTwo - σ.vertexOne) by ring,
      hm, mul_sub, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    ring
  rw [e, norm_mul, norm_exp_ofReal_mul_I, one_mul]

theorem wall_deriv_one_one (z : ℂ) :
    Real.sin σ.θ₃ * ((z - σ.vertexOne) * I).re - Real.cos σ.θ₃ * ((z - σ.vertexOne) * I).im =
      (σ.rotOne z).re := by
  simp only [rotOne, neg_re, mul_re, mul_im, sub_re, sub_im, I_re, I_im,
    σ.vertexOne_re, σ.vertexOne_im]
  rw [show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

theorem wall_deriv_three_one (z : ℂ) :
    Real.sin σ.θ₃ * (z * I).re - Real.cos σ.θ₃ * (z * I).im =
      -(exp (-((σ.θ₃ : ℂ) * I)) * z).re := by
  rw [show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring]
  simp only [mul_re, mul_im, I_re, I_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

theorem contDiff_rotOne : ContDiff ℝ ∞ σ.rotOne := by
  have h : σ.rotOne = fun z => -(exp (-((σ.θ₃ : ℂ) * I)) * (z - σ.vertexOne)) := rfl
  rw [h]
  exact ((Complex.contDiff_const_mul _).comp (contDiff_id.sub contDiff_const)).neg

theorem vertexOne_ne_zero : σ.vertexOne ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [σ.norm_vertexOne, norm_zero] at this
  exact σ.sin_θ₂_pos.ne' this

theorem vertexTwo_ne_zero : σ.vertexTwo ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [σ.norm_vertexTwo, norm_zero] at this
  exact σ.sin_θ₁_pos.ne' this

theorem rotOne_injective : Function.Injective σ.rotOne := by
  intro a b h
  unfold rotOne at h
  have hne := Complex.exp_ne_zero (-((σ.θ₃ : ℂ) * I))
  have : exp (-((σ.θ₃ : ℂ) * I)) * (a - b) = 0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)

theorem midpoint_refl_two (z : ℂ) : ∃ τ : ℝ,
    (z + σ.refl 2 z) / 2 = σ.vertexOne + τ * (σ.vertexTwo - σ.vertexOne) := by
  set w := σ.rotTwo z with hw
  set E := exp (-((σ.θ₂ : ℂ) * I)) with hE
  have hs := σ.sin_θ₃_pos
  have hEE : E * exp ((σ.θ₂ : ℂ) * I) = 1 := by
    rw [hE, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h1 : z - σ.vertexTwo = -(E * w) := by
    rw [hw, rotTwo]
    linear_combination (-(z - σ.vertexTwo)) * hEE
  have hcE : conj E = exp ((σ.θ₂ : ℂ) * I) := by
    rw [hE, show -((σ.θ₂ : ℂ) * I) = ((-σ.θ₂ : ℝ) : ℂ) * I by push_cast; ring,
      conj_exp_mul_I]
    congr 1
    push_cast
    ring
  have h2 : σ.refl 2 z - σ.vertexTwo = -(E * conj w) := by
    change σ.vertexTwo + exp (-(2 * (σ.θ₂ : ℂ) * I)) * conj (z - σ.vertexTwo) - σ.vertexTwo = _
    rw [h1, map_neg, map_mul, hcE]
    have : exp (-(2 * (σ.θ₂ : ℂ) * I)) * exp ((σ.θ₂ : ℂ) * I) = E := by
      rw [hE, ← Complex.exp_add]
      congr 1
      ring
    linear_combination (-conj w) * this
  have h3 : σ.vertexTwo - σ.vertexOne = (Real.sin σ.θ₃ : ℂ) * E := σ.vertexTwo_sub_vertexOne
  have h4 : w + conj w = 2 * (w.re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  refine ⟨1 - w.re / Real.sin σ.θ₃, ?_⟩
  have hτ : (((1 - w.re / Real.sin σ.θ₃ : ℝ)) : ℂ) * (Real.sin σ.θ₃ : ℂ) =
      (Real.sin σ.θ₃ : ℂ) - (w.re : ℂ) := by
    rw [← ofReal_mul, ← ofReal_sub]
    congr 1
    field_simp
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2 + (-E / 2) * h4 +
    (1 - (((1 - w.re / Real.sin σ.θ₃ : ℝ)) : ℂ)) * h3 - E * hτ

theorem vertexOne_ne_vertexTwo {σ : EuclidShape} : σ.vertexOne ≠ σ.vertexTwo := by
  intro h
  have := σ.norm_vertexOne_sub_vertexTwo
  rw [h, sub_self, norm_zero] at this
  exact σ.sin_θ₃_pos.ne' this.symm

theorem wallSide_smul_vertexOne {σ : EuclidShape} (t : ℝ) :
    σ.wallSide 0 ((t : ℂ) * σ.vertexOne) = t * (Real.sin σ.θ₂ * Real.sin σ.θ₃) ∧
      σ.wallSide 1 ((t : ℂ) * σ.vertexOne) = 0 ∧
      σ.wallSide 2 ((t : ℂ) * σ.vertexOne) = (1 - t) * (Real.sin σ.θ₁ * Real.sin σ.θ₂) := by
  have he := σ.sin_θ₁_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [wallSide_zero_apply, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, σ.vertexOne_im]
  · rw [wallSide_one_apply, mul_re, mul_im, ofReal_re, ofReal_im, σ.vertexOne_re,
      σ.vertexOne_im]
    ring
  · rw [wallSide_two_apply, mul_re, mul_im, ofReal_re, ofReal_im, σ.vertexOne_re,
      σ.vertexOne_im, he]
    ring

theorem wallSide_smul_vertexTwo {σ : EuclidShape} (t : ℝ) :
    σ.wallSide 0 ((t : ℂ) * σ.vertexTwo) = 0 ∧
      σ.wallSide 1 ((t : ℂ) * σ.vertexTwo) = t * (Real.sin σ.θ₁ * Real.sin σ.θ₃) ∧
      σ.wallSide 2 ((t : ℂ) * σ.vertexTwo) = (1 - t) * (Real.sin σ.θ₁ * Real.sin σ.θ₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wallSide_zero_apply, vertexTwo, ← ofReal_mul, ofReal_im]
  · rw [wallSide_one_apply, vertexTwo, ← ofReal_mul, ofReal_re, ofReal_im]
    ring
  · rw [wallSide_two_apply, vertexTwo, ← ofReal_mul, ofReal_re, ofReal_im]
    ring

theorem wallSide_segTwo {σ : EuclidShape} (t : ℝ) :
    σ.wallSide 0 (σ.vertexTwo + (t : ℂ) * (σ.vertexOne - σ.vertexTwo)) =
        t * (Real.sin σ.θ₂ * Real.sin σ.θ₃) ∧
      σ.wallSide 1 (σ.vertexTwo + (t : ℂ) * (σ.vertexOne - σ.vertexTwo)) =
        (1 - t) * (Real.sin σ.θ₁ * Real.sin σ.θ₃) ∧
      σ.wallSide 2 (σ.vertexTwo + (t : ℂ) * (σ.vertexOne - σ.vertexTwo)) = 0 := by
  have he := σ.sin_θ₁_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [wallSide_zero_apply]
    simp only [add_im, mul_im, sub_im, sub_re, ofReal_re, ofReal_im, σ.vertexOne_im,
      σ.vertexOne_re, vertexTwo]
    ring
  · rw [wallSide_one_apply]
    simp only [add_im, add_re, mul_im, mul_re, sub_im, sub_re, ofReal_re, ofReal_im,
      σ.vertexOne_im, σ.vertexOne_re, vertexTwo]
    ring
  · rw [wallSide_two_apply]
    simp only [add_im, add_re, mul_im, mul_re, sub_im, sub_re, ofReal_re, ofReal_im,
      σ.vertexOne_im, σ.vertexOne_re, vertexTwo]
    rw [he]
    ring

theorem mem_triangle_of_sides {σ : EuclidShape} {z : ℂ} (h0 : 0 ≤ σ.wallSide 0 z)
    (h1 : 0 ≤ σ.wallSide 1 z) (h2 : 0 ≤ σ.wallSide 2 z) : z ∈ σ.triangle := by
  intro i
  fin_cases i
  exacts [h0, h1, h2]

theorem eq_smul_vertexOne_of_wallOne {σ : EuclidShape} {z : ℂ} (hz : z ∈ σ.triangle)
    (hw : σ.wallSide 1 z = 0) :
    z = ((σ.baryOne z : ℝ) : ℂ) * σ.vertexOne ∧ 0 ≤ σ.baryOne z ∧ σ.baryOne z ≤ 1 := by
  have hb := σ.eq_bary z
  have h2 : σ.baryTwo z = 0 := by rw [baryTwo, hw, zero_div]
  rw [h2, ofReal_zero, zero_mul, zero_add] at hb
  obtain ⟨n1, -, n3⟩ := σ.bary_nonneg hz
  have hs := σ.bary_sum z
  exact ⟨hb, n1, by linarith⟩

theorem eq_smul_vertexTwo_of_wallZero {σ : EuclidShape} {z : ℂ} (hz : z ∈ σ.triangle)
    (hw : σ.wallSide 0 z = 0) :
    z = ((σ.baryTwo z : ℝ) : ℂ) * σ.vertexTwo ∧ 0 ≤ σ.baryTwo z ∧ σ.baryTwo z ≤ 1 := by
  have hb := σ.eq_bary z
  have h1 : σ.baryOne z = 0 := by rw [baryOne, hw, zero_div]
  rw [h1, ofReal_zero, zero_mul, add_zero] at hb
  obtain ⟨-, n2, n3⟩ := σ.bary_nonneg hz
  have hs := σ.bary_sum z
  exact ⟨hb, n2, by linarith⟩

theorem eq_seg_of_wallTwo {σ : EuclidShape} {z : ℂ} (hz : z ∈ σ.triangle)
    (hw : σ.wallSide 2 z = 0) :
    z = σ.vertexTwo + ((σ.baryOne z : ℝ) : ℂ) * (σ.vertexOne - σ.vertexTwo) ∧
      0 ≤ σ.baryOne z ∧ σ.baryOne z ≤ 1 := by
  have hb := σ.eq_bary z
  have h3 : σ.baryThree z = 0 := by rw [baryThree, hw, zero_div]
  have hs := σ.bary_sum z
  obtain ⟨n1, n2, -⟩ := σ.bary_nonneg hz
  have h2 : σ.baryTwo z = 1 - σ.baryOne z := by linarith
  refine ⟨?_, n1, by linarith⟩
  calc z = ((σ.baryTwo z : ℝ) : ℂ) * σ.vertexTwo + ((σ.baryOne z : ℝ) : ℂ) * σ.vertexOne := hb
    _ = _ := by rw [h2]; push_cast; ring

theorem rotOne_segOne {σ : EuclidShape} (τ : ℝ) :
    σ.rotOne (σ.vertexOne + (τ : ℂ) * (σ.vertexTwo - σ.vertexOne)) =
      ((τ * Real.sin σ.θ₃ : ℝ) : ℂ) * exp ((σ.θ₁ : ℂ) * I) := by
  rw [rotOne, add_sub_cancel_left, σ.vertexTwo_sub_vertexOne]
  have hs := σ.θ_sum
  have e : exp (-((σ.θ₃ : ℂ) * I)) * exp (-((σ.θ₂ : ℂ) * I)) = -exp ((σ.θ₁ : ℂ) * I) := by
    rw [← Complex.exp_add, show -((σ.θ₃ : ℂ) * I) + -((σ.θ₂ : ℂ) * I) =
      (σ.θ₁ : ℂ) * I + -(Real.pi * I) by
        rw [show σ.θ₁ = Real.pi - σ.θ₂ - σ.θ₃ by linarith]; push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  rw [ofReal_mul]
  linear_combination (-((τ : ℂ) * ((Real.sin σ.θ₃ : ℝ) : ℂ))) * e

theorem isClosed_triangle : IsClosed σ.triangle := by
  have e : σ.triangle = ⋂ i, {z | 0 ≤ σ.wallSide i z} := by
    ext z
    simp [triangle]
  rw [e]
  refine isClosed_iInter fun i => isClosed_le continuous_const ?_
  fin_cases i
  · exact Complex.continuous_im
  · have h1 : (fun z => σ.wallSide 1 z) =
        fun z => Real.sin σ.θ₃ * z.re - Real.cos σ.θ₃ * z.im :=
      funext σ.wallSide_one_apply
    change Continuous (fun z => σ.wallSide 1 z)
    rw [h1]
    exact (continuous_const.mul Complex.continuous_re).sub
      (continuous_const.mul Complex.continuous_im)
  · have h2 : (fun z => σ.wallSide 2 z) =
        fun z => Real.sin σ.θ₁ * Real.sin σ.θ₂ - Real.sin σ.θ₂ * z.re - Real.cos σ.θ₂ * z.im :=
      funext σ.wallSide_two_apply
    change Continuous (fun z => σ.wallSide 2 z)
    rw [h2]
    exact (continuous_const.sub (continuous_const.mul Complex.continuous_re)).sub
      (continuous_const.mul Complex.continuous_im)

theorem isCompact_triangle_cut (δ : ℝ) : IsCompact {z | z ∈ σ.triangle ∧ δ ≤ ‖z‖} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (σ.isClosed_triangle.inter (isClosed_le continuous_const continuous_norm)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact σ.norm_le_one_of_mem hz.1

theorem half_le_sin_θ₃ : 1 / 2 ≤ Real.sin σ.θ₃ := by
  have hp6 : σ.p₃ ≤ 6 :=
    order_le_six σ.two_le_p₁ σ.two_le_p₂ (by linarith [σ.orders_nat_eq])
  have hp : (0 : ℝ) < σ.p₃ := by have := p_pos_aux σ.two_le_p₃; linarith
  have h1 : Real.pi / 6 ≤ σ.θ₃ :=
    div_le_div_of_nonneg_left Real.pi_pos.le hp (by exact_mod_cast hp6)
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) σ.θ₃_le h1

theorem continuous_wallSide (i : Fin 3) : Continuous (σ.wallSide i) := by
  fin_cases i
  · exact continuous_im
  · change Continuous fun z : ℂ => (exp ((σ.θ₃ : ℂ) * I) * conj z).im
    fun_prop
  · change Continuous fun z : ℂ => (σ.rotTwo z).im
    unfold rotTwo
    fun_prop

theorem continuous_refl (i : Fin 3) : Continuous (σ.refl i) := by
  fin_cases i
  · exact continuous_conj
  · change Continuous fun z : ℂ => exp (2 * (σ.θ₃ : ℂ) * I) * conj z
    fun_prop
  · change Continuous fun z : ℂ =>
      σ.vertexTwo + exp (-(2 * (σ.θ₂ : ℂ) * I)) * conj (z - σ.vertexTwo)
    fun_prop

theorem continuous_rotOne : Continuous σ.rotOne := by
  unfold rotOne
  fun_prop

theorem continuous_rotTwo : Continuous σ.rotTwo := by
  unfold rotTwo
  fun_prop

theorem contAt_normRotTwo (z : ℂ) :
    ContinuousAt (fun u => ‖σ.rotTwo u‖ + (σ.rotTwo u).re) z :=
  (σ.continuous_rotTwo.norm.add (Complex.continuous_re.comp σ.continuous_rotTwo)).continuousAt

theorem contAt_normRotOne (z : ℂ) :
    ContinuousAt (fun u => ‖σ.rotOne u‖ + (σ.rotOne u).re) z :=
  (σ.contDiff_rotOne.continuous.norm.add
    (Complex.continuous_re.comp σ.contDiff_rotOne.continuous)).continuousAt

theorem norm_lt_two_of_mem {z : ℂ} (hz : z ∈ σ.triangle) : ‖z‖ < 2 := by
  linarith [σ.norm_le_one_of_mem hz]

theorem wallSide_lineMap (i : Fin 3) (a b : ℂ) (s : ℝ) :
    σ.wallSide i (a + (s : ℂ) * (b - a)) = (1 - s) * σ.wallSide i a + s * σ.wallSide i b := by
  fin_cases i
  · change (a + (s : ℂ) * (b - a)).im = (1 - s) * a.im + s * b.im
    simp only [add_im, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, zero_mul, add_zero]
    ring
  · change σ.wallSide 1 _ = (1 - s) * σ.wallSide 1 a + s * σ.wallSide 1 b
    simp only [wallSide_one_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re,
      sub_im, zero_mul, sub_zero, add_zero]
    ring
  · change σ.wallSide 2 _ = (1 - s) * σ.wallSide 2 a + s * σ.wallSide 2 b
    simp only [wallSide_two_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re,
      sub_im, zero_mul, sub_zero, add_zero]
    ring

theorem lineMap_mem {a b : ℂ} (ha : a ∈ σ.triangle) (hb : b ∈ σ.triangle) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : a + (s : ℂ) * (b - a) ∈ σ.triangle := fun i => by
  rw [σ.wallSide_lineMap]
  have := ha i
  have := hb i
  have : 0 ≤ 1 - s := by linarith
  positivity

theorem wallSide_one_vertexTwo : σ.wallSide 1 σ.vertexTwo = Real.sin σ.θ₁ * Real.sin σ.θ₃ := by
  rw [wallSide_one_apply, show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _,
    vertexTwo_im]
  ring

theorem abs_wallSide_one_sub_le (z w : ℂ) : |σ.wallSide 1 z - σ.wallSide 1 w| ≤ ‖z - w‖ := by
  change |(exp ((σ.θ₃ : ℂ) * I) * conj z).im - (exp ((σ.θ₃ : ℂ) * I) * conj w).im| ≤ _
  rw [← sub_im, ← mul_sub, ← map_sub]
  refine le_trans (Complex.abs_im_le_norm _) ?_
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]

theorem wallSide_one_eq_proj (z : ℂ) :
    σ.wallSide 1 z = Real.sin σ.θ₁ * (Real.sin σ.θ₃ - (σ.rotTwo z).re) -
      Real.cos σ.θ₁ * σ.wallSide 2 z := by
  have h := σ.rotTwo_eq_rotOne z
  have e : σ.rotOne z = exp ((σ.θ₁ : ℂ) * I) * ((Real.sin σ.θ₃ : ℂ) - σ.rotTwo z) := by
    have e2 : (Real.sin σ.θ₃ : ℂ) - (-(exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z) +
        (Real.sin σ.θ₃ : ℂ)) = exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z := by ring
    rw [h, e2, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [wallSide_one_eq_im_rotOne, e]
  change _ = _ - _ * (σ.rotTwo z).im
  simp only [mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_re, sub_im,
    ofReal_re, ofReal_im]
  ring

theorem wallSide_zero_eq_proj (z : ℂ) :
    σ.wallSide 0 z = Real.sin σ.θ₂ * (σ.rotTwo z).re - Real.cos σ.θ₂ * σ.wallSide 2 z := by
  rw [wallSide_zero_eq_rotTwo, show -((σ.θ₂ : ℂ) * I) = ((-σ.θ₂ : ℝ) : ℂ) * I by push_cast; ring]
  change _ = _ - _ * (σ.rotTwo z).im
  simp only [mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg]
  ring

theorem proj_one_nonneg {z : ℂ} (hz : z ∈ σ.triangle) :
    0 ≤ Real.sin σ.θ₃ - (σ.rotTwo z).re := by
  have h1 := hz 1
  have h2 := hz 2
  rw [σ.wallSide_one_eq_proj] at h1
  by_contra hneg
  have := mul_neg_of_pos_of_neg σ.sin_θ₁_pos (not_le.1 hneg)
  nlinarith [mul_nonneg σ.cos_θ₁_nonneg h2]

theorem proj_two_nonneg {z : ℂ} (hz : z ∈ σ.triangle) : 0 ≤ (σ.rotTwo z).re := by
  have h0 := hz 0
  have h2 := hz 2
  rw [σ.wallSide_zero_eq_proj] at h0
  by_contra hneg
  have := mul_neg_of_pos_of_neg σ.sin_θ₂_pos (not_le.1 hneg)
  nlinarith [mul_nonneg σ.cos_θ₂_nonneg h2]

theorem p₁_mul_le {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ σ.θ₁) :
    0 ≤ (σ.p₁ : ℝ) * ψ ∧ (σ.p₁ : ℝ) * ψ ≤ Real.pi := by
  have hp : (0 : ℝ) ≤ σ.p₁ := Nat.cast_nonneg _
  refine ⟨mul_nonneg hp h0, ?_⟩
  rw [← σ.θ₁_mul, mul_comm σ.θ₁]
  exact mul_le_mul_of_nonneg_left h1 hp

theorem p₂_mul_le {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ σ.θ₂) :
    0 ≤ (σ.p₂ : ℝ) * ψ ∧ (σ.p₂ : ℝ) * ψ ≤ Real.pi := by
  have hp : (0 : ℝ) ≤ σ.p₂ := Nat.cast_nonneg _
  refine ⟨mul_nonneg hp h0, ?_⟩
  rw [← σ.θ₂_mul, mul_comm σ.θ₂]
  exact mul_le_mul_of_nonneg_left h1 hp

theorem p₃_mul_le {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ σ.θ₃) :
    0 ≤ (σ.p₃ : ℝ) * ψ ∧ (σ.p₃ : ℝ) * ψ ≤ Real.pi := by
  have hp : (0 : ℝ) ≤ σ.p₃ := Nat.cast_nonneg _
  refine ⟨mul_nonneg hp h0, ?_⟩
  rw [← σ.θ₃_mul, mul_comm σ.θ₃]
  exact mul_le_mul_of_nonneg_left h1 hp

theorem re_rotOne (z : ℂ) :
    (σ.rotOne z).re = Real.sin σ.θ₂ - (exp (-((σ.θ₃ : ℂ) * I)) * z).re := by
  have hv : exp (-((σ.θ₃ : ℂ) * I)) * σ.vertexOne = (Real.sin σ.θ₂ : ℂ) := by
    rw [vertexOne, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [rotOne, mul_sub, hv, neg_sub, sub_re, ofReal_re]

theorem hasDerivAt_wallSide_two_curve {γ : ℝ → ℂ} {V : ℂ} (hγ : HasDerivAt γ V 0) :
    HasDerivAt (fun t => σ.wallSide 2 (γ t))
      (-(Real.sin σ.θ₂ * V.re) - Real.cos σ.θ₂ * V.im) 0 := by
  have hre : HasDerivAt (fun t => (γ t).re) V.re 0 := by
    refine (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    simp
  have him : HasDerivAt (fun t => (γ t).im) V.im 0 := by
    refine (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    simp
  have e : (fun t => σ.wallSide 2 (γ t)) = fun t => Real.sin σ.θ₁ * Real.sin σ.θ₂ -
      Real.sin σ.θ₂ * (γ t).re - Real.cos σ.θ₂ * (γ t).im := by
    funext t
    rw [Geometry.Euclidean.EuclidShape.wallSide_two_apply]
  rw [e]
  refine ((hasDerivAt_const _ _).sub (hre.const_mul _)).sub (him.const_mul _) |>.congr_deriv ?_
  ring

theorem inner_circThree_one (z : ℂ) :
    (z - σ.vertexOne).re * (z * I).re + (z - σ.vertexOne).im * (z * I).im =
      -(Real.sin σ.θ₂ * σ.wallSide 1 z) := by
  rw [Geometry.Euclidean.EuclidShape.wallSide_one_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, σ.vertexOne_re, σ.vertexOne_im]
  ring

theorem inner_circThree_two (z : ℂ) :
    (z - σ.vertexTwo).re * (z * I).re + (z - σ.vertexTwo).im * (z * I).im =
      Real.sin σ.θ₁ * σ.wallSide 0 z := by
  rw [Geometry.Euclidean.EuclidShape.wallSide_zero_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _, σ.vertexTwo_im]
  ring

theorem wall_deriv_one_two (z : ℂ) :
    -(Real.sin σ.θ₂ * ((z - σ.vertexOne) * I).re) - Real.cos σ.θ₂ * ((z - σ.vertexOne) * I).im =
      (σ.rotTwo z).re - Real.sin σ.θ₃ := by
  have h := σ.rotTwo_eq_rotOne z
  have e : (σ.rotTwo z).re - Real.sin σ.θ₃ = -(exp ((σ.θ₂ : ℂ) * I) * (z - σ.vertexOne)).re := by
    have hm := σ.vertexTwo_sub_vertexOne
    rw [Geometry.Euclidean.EuclidShape.rotTwo, show z - σ.vertexTwo = (z - σ.vertexOne) - (σ.vertexTwo - σ.vertexOne) by ring,
      hm, mul_sub, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    simp only [neg_re, sub_re, ofReal_re]
    ring
  rw [e]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

theorem wall_deriv_two_two (z : ℂ) :
    -(Real.sin σ.θ₂ * ((z - σ.vertexTwo) * I).re) - Real.cos σ.θ₂ * ((z - σ.vertexTwo) * I).im =
      (σ.rotTwo z).re := by
  simp only [Geometry.Euclidean.EuclidShape.rotTwo, neg_re, mul_re, mul_im, sub_re, sub_im, I_re, I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

theorem contDiff_rotTwo : ContDiff ℝ ∞ σ.rotTwo := by
  have h : σ.rotTwo = fun z => -(exp ((σ.θ₂ : ℂ) * I) * (z - σ.vertexTwo)) := rfl
  rw [h]
  exact ((Complex.contDiff_const_mul _).comp (contDiff_id.sub contDiff_const)).neg

theorem contDiff_wallSide (i : Fin 3) : ContDiff ℝ ∞ (σ.wallSide i) := by
  fin_cases i
  · exact Complex.contDiff_im
  · have h : σ.wallSide 1 = fun z => Real.sin σ.θ₃ * z.re - Real.cos σ.θ₃ * z.im :=
      funext σ.wallSide_one_apply
    change ContDiff ℝ ∞ (σ.wallSide 1)
    rw [h]
    exact (contDiff_const.mul Complex.contDiff_re).sub (contDiff_const.mul Complex.contDiff_im)
  · change ContDiff ℝ ∞ (fun z => (σ.rotTwo z).im)
    exact Complex.contDiff_im.comp σ.contDiff_rotTwo

theorem exp_neg_mul_vertexOne :
    exp (-((σ.θ₃ : ℂ) * I)) * σ.vertexOne = (Real.sin σ.θ₂ : ℂ) := by
  rw [Geometry.Euclidean.EuclidShape.vertexOne, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private theorem rad_le_one_aux {a b c : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : 0 < c) :
    (a + b - c) / 2 < 1 := by linarith

theorem radOne_lt_one : σ.radOne < 1 :=
  rad_le_one_aux (_root_.Real.sin_le_one _) (_root_.Real.sin_le_one _) σ.sin_θ₁_pos

theorem radThree_lt_one : σ.radThree < 1 :=
  rad_le_one_aux (_root_.Real.sin_le_one _) (_root_.Real.sin_le_one _) σ.sin_θ₃_pos

theorem radTwo_lt_one : σ.radTwo < 1 :=
  rad_le_one_aux (_root_.Real.sin_le_one _) (_root_.Real.sin_le_one _) σ.sin_θ₂_pos

theorem norm_lineMap_sub (c z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖c + (s : ℂ) * (z - c) - c‖ = s * ‖z - c‖ := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]

theorem contDiffAt_dist_vertexOne {z : ℂ} (h : z ≠ σ.vertexOne) :
    ContDiffAt ℝ ∞ (fun u => ‖u - σ.vertexOne‖) z :=
  (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 h)

theorem contDiffAt_dist_vertexTwo {z : ℂ} (h : z ≠ σ.vertexTwo) :
    ContDiffAt ℝ ∞ (fun u => ‖u - σ.vertexTwo‖) z :=
  (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 h)

theorem one_le_p₁ : 1 ≤ σ.p₁ := le_trans (by norm_num) σ.two_le_p₁

theorem one_le_p₂ : 1 ≤ σ.p₂ := le_trans (by norm_num) σ.two_le_p₂

theorem one_le_p₃ : 1 ≤ σ.p₃ := le_trans (by norm_num) σ.two_le_p₃

theorem abs_wallSide_two_sub_le (z w : ℂ) : |σ.wallSide 2 z - σ.wallSide 2 w| ≤ ‖z - w‖ := by
  change |(σ.rotTwo z).im - (σ.rotTwo w).im| ≤ ‖z - w‖
  have h : |(σ.rotTwo z).im - (σ.rotTwo w).im| ≤ ‖σ.rotTwo z - σ.rotTwo w‖ := by
    simpa only [sub_im] using Complex.abs_im_le_norm (σ.rotTwo z - σ.rotTwo w)
  have hrot : σ.rotTwo z - σ.rotTwo w = -(exp ((σ.θ₂ : ℂ) * I) * (z - w)) := by
    unfold rotTwo
    ring
  rwa [hrot, norm_neg, norm_mul, norm_exp_ofReal_mul_I, one_mul] at h

theorem abs_wallSide_sub_le (i : Fin 3) (z w : ℂ) :
    |σ.wallSide i z - σ.wallSide i w| ≤ ‖z - w‖ := by
  fin_cases i
  · change |z.im - w.im| ≤ _
    rw [← sub_im]
    exact Complex.abs_im_le_norm _
  · change |(exp ((σ.θ₃ : ℂ) * I) * conj z).im - (exp ((σ.θ₃ : ℂ) * I) * conj w).im| ≤ _
    rw [← sub_im, ← mul_sub, ← map_sub]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
  · change |(σ.rotTwo z).im - (σ.rotTwo w).im| ≤ _
    rw [← sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    have : σ.rotTwo z - σ.rotTwo w = -(exp ((σ.θ₂ : ℂ) * I) * (z - w)) := by
      simp only [rotTwo]; ring
    rw [this, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem contAt_wallSide (i : Fin 3) (z : ℂ) : ContinuousAt (σ.wallSide i) z :=
  (σ.contDiff_wallSide i).continuous.continuousAt

theorem contAt_abs_wallSide (z : ℂ) : ContinuousAt (fun u => |σ.wallSide 2 u|) z :=
  ((σ.contDiff_wallSide 2).continuous.abs).continuousAt

theorem contAt_re_rotTwo (z : ℂ) : ContinuousAt (fun u => (σ.rotTwo u).re) z :=
  (Complex.contDiff_re.comp σ.contDiff_rotTwo).continuous.continuousAt

theorem contAt_normAddRe (z : ℂ) : ContinuousAt (fun u : ℂ => ‖u‖ + u.re) z :=
  (continuous_norm.add Complex.continuous_re).continuousAt

theorem norm_sub_vertexOne_ge (z : ℂ) :
    Real.sin σ.θ₃ - ‖z - σ.vertexTwo‖ ≤ ‖z - σ.vertexOne‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub σ.vertexOne z σ.vertexTwo
  rw [norm_vertexOne_sub_vertexTwo, ← norm_neg (σ.vertexOne - z), neg_sub] at h
  linarith

theorem cos_θ₁_eq : Real.cos σ.θ₁ = Real.sin σ.θ₂ * Real.sin σ.θ₃ -
    Real.cos σ.θ₂ * Real.cos σ.θ₃ := by
  rw [show σ.θ₁ = Real.pi - (σ.θ₂ + σ.θ₃) by linarith [σ.θ_sum], Real.cos_pi_sub,
    Real.cos_add]
  ring

theorem cos_θ₂_eq : Real.cos σ.θ₂ = Real.sin σ.θ₁ * Real.sin σ.θ₃ -
    Real.cos σ.θ₁ * Real.cos σ.θ₃ := by
  rw [show σ.θ₂ = Real.pi - (σ.θ₁ + σ.θ₃) by linarith [σ.θ_sum], Real.cos_pi_sub,
    Real.cos_add]
  ring

theorem cos_θ₃_eq : Real.cos σ.θ₃ = Real.sin σ.θ₁ * Real.sin σ.θ₂ -
    Real.cos σ.θ₁ * Real.cos σ.θ₂ := by
  rw [show σ.θ₃ = Real.pi - (σ.θ₁ + σ.θ₂) by linarith [σ.θ_sum], Real.cos_pi_sub,
    Real.cos_add]
  ring

theorem lawOfCosines_one : Real.sin σ.θ₂ ^ 2 + Real.sin σ.θ₃ ^ 2 - Real.sin σ.θ₁ ^ 2 =
    2 * Real.sin σ.θ₂ * Real.sin σ.θ₃ * Real.cos σ.θ₁ := by
  rw [σ.sin_θ₁_eq, σ.cos_θ₁_eq]
  have h2 := Real.sin_sq_add_cos_sq σ.θ₂
  have h3 := Real.sin_sq_add_cos_sq σ.θ₃
  linear_combination (-(Real.sin σ.θ₂ ^ 2)) * h3 - Real.sin σ.θ₃ ^ 2 * h2

theorem lawOfCosines_two : Real.sin σ.θ₁ ^ 2 + Real.sin σ.θ₃ ^ 2 - Real.sin σ.θ₂ ^ 2 =
    2 * Real.sin σ.θ₁ * Real.sin σ.θ₃ * Real.cos σ.θ₂ := by
  rw [σ.sin_θ₂_eq, σ.cos_θ₂_eq]
  have h1 := Real.sin_sq_add_cos_sq σ.θ₁
  have h3 := Real.sin_sq_add_cos_sq σ.θ₃
  linear_combination (-(Real.sin σ.θ₁ ^ 2)) * h3 - Real.sin σ.θ₃ ^ 2 * h1

theorem lawOfCosines_three : Real.sin σ.θ₁ ^ 2 + Real.sin σ.θ₂ ^ 2 - Real.sin σ.θ₃ ^ 2 =
    2 * Real.sin σ.θ₁ * Real.sin σ.θ₂ * Real.cos σ.θ₃ := by
  rw [σ.sin_θ₃_eq, σ.cos_θ₃_eq]
  have h1 := Real.sin_sq_add_cos_sq σ.θ₁
  have h2 := Real.sin_sq_add_cos_sq σ.θ₂
  linear_combination (-(Real.sin σ.θ₁ ^ 2)) * h2 - Real.sin σ.θ₂ ^ 2 * h1

theorem radOne_lt_altitude : σ.radOne < Real.sin σ.θ₂ * Real.sin σ.θ₃ := by
  have he := σ.sin_θ₁_eq
  have a2 := DifferentialGeometry.Analysis.Real.one_le_sin_add_cos σ.θ₂_pos σ.θ₂_le
  have a3 := DifferentialGeometry.Analysis.Real.one_le_sin_add_cos σ.θ₃_pos σ.θ₃_le
  have h1 := σ.sin_θ₁_pos
  have h2 := σ.sin_θ₂_pos
  have h3 := σ.sin_θ₃_pos
  have hc2 := σ.cos_θ₂_nonneg
  have hc3 := σ.cos_θ₃_nonneg
  have hstrict : 0 < Real.cos σ.θ₂ ∨ 0 < Real.cos σ.θ₃ := by
    by_contra hc
    push Not at hc
    have e2 : Real.cos σ.θ₂ = 0 := le_antisymm hc.1 hc2
    have e3 : Real.cos σ.θ₃ = 0 := le_antisymm hc.2 hc3
    rw [e2, e3] at he
    linarith
  rw [Geometry.Euclidean.EuclidShape.radOne, he]
  rcases hstrict with h | h
  · have : 1 < Real.sin σ.θ₂ + Real.cos σ.θ₂ := by
      have hp := Real.sin_sq_add_cos_sq σ.θ₂
      nlinarith [mul_pos h2 h]
    nlinarith [mul_pos h3 (by linarith : 0 < Real.sin σ.θ₂ + Real.cos σ.θ₂ - 1),
      mul_nonneg h2.le (by linarith : 0 ≤ Real.sin σ.θ₃ + Real.cos σ.θ₃ - 1)]
  · have : 1 < Real.sin σ.θ₃ + Real.cos σ.θ₃ := by
      have hp := Real.sin_sq_add_cos_sq σ.θ₃
      nlinarith [mul_pos h3 h]
    nlinarith [mul_pos h2 (by linarith : 0 < Real.sin σ.θ₃ + Real.cos σ.θ₃ - 1),
      mul_nonneg h3.le (by linarith : 0 ≤ Real.sin σ.θ₂ + Real.cos σ.θ₂ - 1)]

theorem radTwo_lt_altitude : σ.radTwo < Real.sin σ.θ₁ * Real.sin σ.θ₃ := by
  have he := σ.sin_θ₂_eq
  have a1 := DifferentialGeometry.Analysis.Real.one_le_sin_add_cos σ.θ₁_pos σ.θ₁_le
  have a3 := DifferentialGeometry.Analysis.Real.one_le_sin_add_cos σ.θ₃_pos σ.θ₃_le
  have h1 := σ.sin_θ₁_pos
  have h2 := σ.sin_θ₂_pos
  have h3 := σ.sin_θ₃_pos
  have hc1 := σ.cos_θ₁_nonneg
  have hc3 := σ.cos_θ₃_nonneg
  have hstrict : 0 < Real.cos σ.θ₁ ∨ 0 < Real.cos σ.θ₃ := by
    by_contra hc
    push Not at hc
    have e1 : Real.cos σ.θ₁ = 0 := le_antisymm hc.1 hc1
    have e3 : Real.cos σ.θ₃ = 0 := le_antisymm hc.2 hc3
    rw [e1, e3] at he
    linarith
  rw [Geometry.Euclidean.EuclidShape.radTwo, he]
  rcases hstrict with h | h
  · have : 1 < Real.sin σ.θ₁ + Real.cos σ.θ₁ := by
      have hp := Real.sin_sq_add_cos_sq σ.θ₁
      nlinarith [mul_pos h1 h]
    nlinarith [mul_pos h3 (by linarith : 0 < Real.sin σ.θ₁ + Real.cos σ.θ₁ - 1),
      mul_nonneg h1.le (by linarith : 0 ≤ Real.sin σ.θ₃ + Real.cos σ.θ₃ - 1)]
  · have : 1 < Real.sin σ.θ₃ + Real.cos σ.θ₃ := by
      have hp := Real.sin_sq_add_cos_sq σ.θ₃
      nlinarith [mul_pos h3 h]
    nlinarith [mul_pos h1 (by linarith : 0 < Real.sin σ.θ₃ + Real.cos σ.θ₃ - 1),
      mul_nonneg h3.le (by linarith : 0 ≤ Real.sin σ.θ₁ + Real.cos σ.θ₁ - 1)]

theorem rotTwo_re_eq (z : ℂ) : (σ.rotTwo z).re = -(Real.cos σ.θ₂ * z.re) +
    Real.cos σ.θ₂ * Real.sin σ.θ₁ + Real.sin σ.θ₂ * z.im := by
  simp only [Geometry.Euclidean.EuclidShape.rotTwo, neg_re, mul_re, sub_re, sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, show σ.vertexTwo.re = Real.sin σ.θ₁ from Complex.ofReal_re _, σ.vertexTwo_im]
  ring

theorem norm_sub_eq_rotTwo (z w : ℂ) : ‖z - w‖ = ‖σ.rotTwo z - σ.rotTwo w‖ := by
  rw [Geometry.Euclidean.EuclidShape.rotTwo, Geometry.Euclidean.EuclidShape.rotTwo, neg_sub_neg, ← mul_sub, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_sub_rev]
  congr 1
  ring

theorem norm_sq_sub_vertexTwo (z : ℂ) : ‖z - σ.vertexTwo‖ ^ 2 =
    (σ.rotTwo z).re ^ 2 + σ.wallSide 2 z ^ 2 := by
  rw [σ.norm_sub_eq_rotTwo z σ.vertexTwo]
  have h0 : σ.rotTwo σ.vertexTwo = 0 := by
    simp [rotTwo]
  rw [h0, sub_zero, _root_.DifferentialGeometry.Geometry.sq_norm_complex]
  rfl

theorem norm_sq_sub_vertexOne (z : ℂ) : ‖z - σ.vertexOne‖ ^ 2 =
    (Real.sin σ.θ₃ - (σ.rotTwo z).re) ^ 2 + σ.wallSide 2 z ^ 2 := by
  rw [σ.norm_sub_vertexOne_eq_rotTwo, _root_.DifferentialGeometry.Geometry.sq_norm_complex]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub, neg_sq]
  rfl

theorem shape236_θ₁ : Geometry.Euclidean.EuclidShape.shape236.θ₁ = Real.pi / 2 := by
  simp [Geometry.Euclidean.EuclidShape.θ₁, Geometry.Euclidean.EuclidShape.shape236]

theorem shape236_θ₂ : Geometry.Euclidean.EuclidShape.shape236.θ₂ = Real.pi / 3 := by
  simp [Geometry.Euclidean.EuclidShape.θ₂, Geometry.Euclidean.EuclidShape.shape236]

theorem shape236_θ₃ : Geometry.Euclidean.EuclidShape.shape236.θ₃ = Real.pi / 6 := by
  simp [Geometry.Euclidean.EuclidShape.θ₃, Geometry.Euclidean.EuclidShape.shape236]

theorem triangle_vertexOne_vertexTwo (z : ℂ) :
    Real.sin σ.θ₃ ≤ ‖z - σ.vertexOne‖ + ‖z - σ.vertexTwo‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub σ.vertexOne z σ.vertexTwo
  rw [Geometry.Euclidean.EuclidShape.norm_vertexOne_sub_vertexTwo, ← norm_neg (σ.vertexOne - z), neg_sub] at h
  exact h

theorem norm_sub_vertexTwo_ge (z : ℂ) :
    Real.sin σ.θ₃ - ‖z - σ.vertexOne‖ ≤ ‖z - σ.vertexTwo‖ := by
  linarith [σ.triangle_vertexOne_vertexTwo z]

theorem norm_ge_of_vertexOne (z : ℂ) : Real.sin σ.θ₂ - ‖z - σ.vertexOne‖ ≤ ‖z‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub σ.vertexOne z 0
  rw [sub_zero, sub_zero, Geometry.Euclidean.EuclidShape.norm_vertexOne, ← norm_neg (σ.vertexOne - z), neg_sub] at h
  linarith

theorem norm_ge_of_vertexTwo (z : ℂ) : Real.sin σ.θ₁ - ‖z - σ.vertexTwo‖ ≤ ‖z‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub σ.vertexTwo z 0
  rw [sub_zero, sub_zero, Geometry.Euclidean.EuclidShape.norm_vertexTwo, ← norm_neg (σ.vertexTwo - z), neg_sub] at h
  linarith

theorem wallSide_two_of_wallZero {z : ℂ} (hz : z ∈ σ.triangle) (hw : σ.wallSide 0 z = 0) :
    σ.wallSide 2 z = Real.sin σ.θ₂ * ‖z - σ.vertexTwo‖ := by
  have h0 := σ.wallSide_zero_eq_proj z
  rw [hw] at h0
  have hn := σ.norm_sq_sub_vertexTwo z
  have hX := σ.proj_two_nonneg hz
  have hW := hz 2
  have hs := σ.sin_θ₂_pos
  have hcs := Real.sin_sq_add_cos_sq σ.θ₂
  have key : σ.wallSide 2 z ^ 2 = (Real.sin σ.θ₂ * ‖z - σ.vertexTwo‖) ^ 2 := by
    have e : Real.sin σ.θ₂ * (σ.rotTwo z).re = Real.cos σ.θ₂ * σ.wallSide 2 z := by linarith
    have e2 : Real.sin σ.θ₂ ^ 2 * (σ.rotTwo z).re ^ 2 =
        Real.cos σ.θ₂ ^ 2 * σ.wallSide 2 z ^ 2 := by
      rw [← mul_pow, ← mul_pow, e]
    rw [mul_pow, hn]
    linear_combination (-1 : ℝ) * e2 - σ.wallSide 2 z ^ 2 * hcs
  exact (pow_left_inj₀ hW (by positivity) two_ne_zero).1 key

theorem wallSide_two_of_wallOne {z : ℂ} (hz : z ∈ σ.triangle) (hw : σ.wallSide 1 z = 0) :
    σ.wallSide 2 z = Real.sin σ.θ₁ * ‖z - σ.vertexOne‖ := by
  have h1 := σ.wallSide_one_eq_proj z
  rw [hw] at h1
  have hn := σ.norm_sq_sub_vertexOne z
  have hW := hz 2
  have hs := σ.sin_θ₁_pos
  have hcs := Real.sin_sq_add_cos_sq σ.θ₁
  have key : σ.wallSide 2 z ^ 2 = (Real.sin σ.θ₁ * ‖z - σ.vertexOne‖) ^ 2 := by
    have e : Real.sin σ.θ₁ * (Real.sin σ.θ₃ - (σ.rotTwo z).re) =
        Real.cos σ.θ₁ * σ.wallSide 2 z := by linarith
    have e2 : Real.sin σ.θ₁ ^ 2 * (Real.sin σ.θ₃ - (σ.rotTwo z).re) ^ 2 =
        Real.cos σ.θ₁ ^ 2 * σ.wallSide 2 z ^ 2 := by
      rw [← mul_pow, ← mul_pow, e]
    rw [mul_pow, hn]
    linear_combination (-1 : ℝ) * e2 - σ.wallSide 2 z ^ 2 * hcs
  exact (pow_left_inj₀ hW (by positivity) two_ne_zero).1 key

end EuclidShape

theorem im_ofReal_add_ofReal_mul_exp_nonneg {c S Θ : ℝ} (hS : 0 ≤ S) (hΘ : 0 ≤ Θ ∧ Θ ≤ Real.pi) :
    0 ≤ ((c : ℂ) + (S : ℂ) * exp ((Θ : ℂ) * I)).im := by
  rw [add_im, ofReal_im, zero_add, im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg hS (Real.sin_nonneg_of_nonneg_of_le_pi hΘ.1 hΘ.2)

theorem im_ofReal_add_ofReal_mul_exp_pos {c S Θ : ℝ} (hS : 0 < S) (hΘ : 0 < Θ ∧ Θ < Real.pi) :
    0 < ((c : ℂ) + (S : ℂ) * exp ((Θ : ℂ) * I)).im := by
  rw [add_im, ofReal_im, zero_add, im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_pos hS (Real.sin_pos_of_pos_of_lt_pi hΘ.1 hΘ.2)

theorem natCast_mul_mem_Ioo_pi {p : ℕ} (hp : 1 ≤ p) {θ ψ : ℝ} (hθ : θ * p = Real.pi) (h0 : 0 < ψ)
    (h1 : ψ < θ) : 0 < (p : ℝ) * ψ ∧ (p : ℝ) * ψ < Real.pi := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨mul_pos hp' h0, ?_⟩
  rw [← hθ, mul_comm θ]
  exact mul_lt_mul_of_pos_left h1 hp'

theorem natCast_mul_mem_Icc_pi {p : ℕ} {θ ψ : ℝ} (hθ : θ * p = Real.pi) (h0 : 0 ≤ ψ)
    (h1 : ψ ≤ θ) : 0 ≤ (p : ℝ) * ψ ∧ (p : ℝ) * ψ ≤ Real.pi := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  refine ⟨mul_nonneg hp h0, ?_⟩
  rw [← hθ, mul_comm θ]
  exact mul_le_mul_of_nonneg_left h1 hp

theorem pi_sub_natCast_mul_mem_Icc {p : ℕ} {θ ψ : ℝ} (hθ : θ * p = Real.pi) (h0 : 0 ≤ ψ)
    (h1 : ψ ≤ θ) : 0 ≤ Real.pi - (p : ℝ) * ψ ∧ Real.pi - (p : ℝ) * ψ ≤ Real.pi := by
  obtain ⟨a, b⟩ := natCast_mul_mem_Icc_pi hθ h0 h1
  constructor <;> linarith

end DifferentialGeometry.Geometry.Euclidean
