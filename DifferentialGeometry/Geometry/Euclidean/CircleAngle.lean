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

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Euclidean

open DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem halfArg_polar {S R J : ℝ} (hS : 0 < S) (hSR : 0 < S + R) (h : R ^ 2 + J ^ 2 = S ^ 2) :
    (⟨R, J⟩ : ℂ) = (S : ℂ) * exp ((halfArg S R J : ℂ) * I) :=
  polar_of_cos_sin hS (halfArg_cos hS hSR h) (halfArg_sin hS hSR h)

end DifferentialGeometry.Geometry.Euclidean
