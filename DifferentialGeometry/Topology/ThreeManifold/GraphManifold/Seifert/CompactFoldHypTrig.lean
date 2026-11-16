module

public import DifferentialGeometry.Geometry.Hyperbolic.TriangleTrig
public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSpec
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace HypFold

open DifferentialGeometry.Geometry.Hyperbolic

theorem hTan_swap (α β γ : ℝ) : hTan β α γ = hTan α β γ := by
  rw [hTan, hTan, hDelta_swap_left, ← Real.cos_neg (β - α), neg_sub]

section Angles

variable {α β γ : ℝ}

theorem hTan_pos (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 2)
    (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) : 0 < hTan α β γ :=
  div_pos (Real.sqrt_pos.2 (hDelta_pos hα hα' hβ hβ' hγ hγ' hs))
    (hTan_den_pos hα hα' hβ hβ' hγ hγ')

theorem hTan_sq (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 2)
    (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) :
    hTan α β γ ^ 2 = (Real.cos γ + Real.cos (α + β)) / (Real.cos γ + Real.cos (α - β)) := by
  have hD := hTan_den_pos hα hα' hβ hβ' hγ hγ'
  rw [hTan, div_pow, Real.sq_sqrt (hDelta_pos hα hα' hβ hβ' hγ hγ' hs).le, hDelta_eq]
  field_simp

theorem hTan_lt_one (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 2)
    (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) : hTan α β γ < 1 := by
  have hD := hTan_den_pos hα hα' hβ hβ' hγ hγ'
  have hp := hTan_pos hα hα' hβ hβ' hγ hγ' hs
  have h2 := hTan_sq hα hα' hβ hβ' hγ hγ' hs
  have hsa := Geometry.Euclidean.EuclidShape.sin_pos_aux hα hα'
  have hsb := Geometry.Euclidean.EuclidShape.sin_pos_aux hβ hβ'
  have hlt : Real.cos (α + β) < Real.cos (α - β) := by
    rw [Real.cos_add, Real.cos_sub]
    nlinarith
  have : hTan α β γ ^ 2 < 1 := by
    rw [h2, div_lt_one hD]
    linarith
  nlinarith

theorem sqrt_sideCos_eq (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β)
    (hβ' : β ≤ Real.pi / 2) (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) :
    Real.sqrt ((CompactShape.sideCos α β γ - 1) / (CompactShape.sideCos α β γ + 1)) =
      hTan α β γ := by
  have hsa := Geometry.Euclidean.EuclidShape.sin_pos_aux hα hα'
  have hsb := Geometry.Euclidean.EuclidShape.sin_pos_aux hβ hβ'
  have hD := hTan_den_pos hα hα' hβ hβ' hγ hγ'
  have e : (CompactShape.sideCos α β γ - 1) / (CompactShape.sideCos α β γ + 1) =
      hTan α β γ ^ 2 := by
    rw [hTan_sq hα hα' hβ hβ' hγ hγ' hs, CompactShape.sideCos]
    have hsab : Real.sin α * Real.sin β ≠ 0 := (mul_pos hsa hsb).ne'
    have e1 : (Real.cos γ + Real.cos α * Real.cos β) / (Real.sin α * Real.sin β) - 1 =
        (Real.cos γ + Real.cos (α + β)) / (Real.sin α * Real.sin β) := by
      rw [Real.cos_add, div_sub_one hsab]
      ring_nf
    have e2 : (Real.cos γ + Real.cos α * Real.cos β) / (Real.sin α * Real.sin β) + 1 =
        (Real.cos γ + Real.cos (α - β)) / (Real.sin α * Real.sin β) := by
      rw [Real.cos_sub, div_add_one hsab]
      ring_nf
    rw [e1, e2, div_div_div_cancel_right₀ hsab]
  rw [e, Real.sqrt_sq (hTan_pos hα hα' hβ hβ' hγ hγ' hs).le]

theorem key_of_placement {a b c α γ : ℝ}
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

theorem lt_oplus_of_key {a b c k : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1) (hb1 : b < 1)
    (hc : 0 ≤ c) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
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

theorem hTan_lt_oplus (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β)
    (hβ' : β ≤ Real.pi / 2) (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) :
    hTan α β γ < oplus (hTan α γ β) (hTan β γ α) :=
  lt_oplus_of_key (hTan_pos hα hα' hγ hγ' hβ hβ' (by linarith))
    (hTan_pos hβ hβ' hγ hγ' hα hα' (by linarith))
    (hTan_lt_one hα hα' hγ hγ' hβ hβ' (by linarith))
    (hTan_lt_one hβ hβ' hγ hγ' hα hα' (by linarith))
    (hTan_pos hα hα' hβ hβ' hγ hγ' hs).le (Geometry.Euclidean.EuclidShape.cos_nonneg_aux hγ hγ') (Real.cos_le_one γ)
    (key_of_placement (hTan_placement hα hα' hβ hβ' hγ hγ' hs))

end Angles

end HypFold

end DifferentialGeometry.Topology.ThreeManifold.Seifert
