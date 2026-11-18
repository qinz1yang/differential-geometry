module

public import DifferentialGeometry.Geometry.Hyperbolic.PoincareDisc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

def discInv (a w : ℂ) : ℂ := (a - conj a * w) / (1 - w)

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Hyperbolic.UpperHalfPlane

open DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem cayleyTransform_circleMap {a w : ℂ} (ha : 0 < a.im) (hw : ‖w‖ < 1) :
    coneDisc a (discInv a w) = w := by
  have h1 : 1 - w ≠ 0 := by
    intro h
    have hw1 : w = 1 := (sub_eq_zero.1 h).symm
    rw [hw1, norm_one] at hw
    exact lt_irrefl 1 hw
  have h2 : a - conj a ≠ 0 := by
    intro h
    have h3 := congrArg Complex.im h
    simp at h3
    linarith
  unfold coneDisc discInv
  have e1 : (a - conj a * w) / (1 - w) - a = w * (a - conj a) / (1 - w) := by
    field_simp
    ring
  have e2 : (a - conj a * w) / (1 - w) - conj a = (a - conj a) / (1 - w) := by
    field_simp
    ring
  rw [e1, e2]
  field_simp

theorem cayleyTransformInv_im (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    (discInv a w).im = a.im * (1 - normSq w) / normSq (1 - w) := by
  have h1 : 1 - w ≠ 0 := by
    intro h
    have hw1 : w = 1 := (sub_eq_zero.1 h).symm
    rw [hw1, norm_one] at hw
    exact lt_irrefl 1 hw
  have hn : normSq (1 - w) ≠ 0 := normSq_eq_zero.not.2 h1
  rw [discInv, div_im]
  simp only [sub_im, sub_re, mul_im, mul_re, conj_re, conj_im, one_re, one_im]
  rw [normSq_apply, normSq_apply] at *
  field_simp
  ring


theorem normSq_eq_one_add_neg_re_div_im_sq_mul_im_sq {ζ : ℂ} (hY : 0 < ζ.im) :
    -ζ.re = (-ζ.re / ζ.im) * ζ.im ∧ normSq ζ = (1 + (-ζ.re / ζ.im) ^ 2) * ζ.im ^ 2 := by
  constructor
  · field_simp
  · rw [normSq_apply]
    field_simp
    ring

theorem im_pos_of_upperHalf_mem_nhds {u : ℂ} (h : {v : ℂ | 0 ≤ v.im} ∈ 𝓝 u) : 0 < u.im := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h
  by_contra hle
  push Not at hle
  have hmem : u - ((ε / 2 : ℝ) : ℂ) * I ∈ Metric.ball u ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have := hball hmem
  change 0 ≤ (u - ((ε / 2 : ℝ) : ℂ) * I).im at this
  simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
    add_zero] at this
  linarith

end DifferentialGeometry.Geometry.Hyperbolic.UpperHalfPlane
