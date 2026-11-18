module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Calculus.SmoothTransition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology Function

namespace DifferentialGeometry.Analysis

theorem eq_zero_of_abs_add_mul_lt {len : ℕ} (hlen : 0 < len) {x y : ℝ} {m : ℤ}
    (h : y = x + 4 * len * m) (hxy : |y - x| < 4) : m = 0 := by
  have hL : (1 : ℝ) ≤ len := Nat.one_le_cast.mpr hlen
  have h1 : |(4 * len : ℝ) * m| < 4 := by
    have : y - x = 4 * len * m := by linarith
    rw [← this]
    exact hxy
  have h2 : |(m : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity)] at h1
    by_contra hc
    have := mul_le_mul (le_refl (4 * (len : ℝ))) (not_lt.mp hc) zero_le_one (by positivity)
    nlinarith
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast h2)

theorem tendsto_rpow_sub_seq {T t₀ γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun j : ℕ => (T - (T - (T - t₀) / (j + 2))) ^ γ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => (T - t₀) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
    have := tendsto_natCast_atTop_atTop (R := ℝ)
    exact (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 this))
  have h2 : ContinuousAt (fun r : ℝ => r ^ γ) 0 := Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)
  have h3 := h2.tendsto.comp h1
  rw [Real.zero_rpow hγ.ne'] at h3
  refine h3.congr fun j => ?_
  simp only [Function.comp]
  ring_nf

end DifferentialGeometry.Analysis

namespace Real.smoothAbs

theorem deriv_lt_one {w x : ℝ} (hw : 0 < w) (hx : x < w) :
    _root_.deriv (Real.smoothAbs w) x < 1 := by
  rw [Real.smoothAbs.deriv]
  have : 0 < Real.smoothTransition ((w - x) / (2 * w)) :=
    Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by positivity))
  linarith

theorem neg_one_lt_deriv {w x : ℝ} (hw : 0 < w) (hx : -w < x) :
    -1 < _root_.deriv (Real.smoothAbs w) x := by
  rw [Real.smoothAbs.deriv]
  have : Real.smoothTransition ((w - x) / (2 * w)) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one (by rw [div_lt_one (by positivity)]; linarith)
  linarith

end Real.smoothAbs
