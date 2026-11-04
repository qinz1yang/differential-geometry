module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem bilin_map_map_of_conformal_of_symm {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hg_symm : ∀ x y : V, g x y = g y x) (A : ℂ →L[ℝ] V) {lam : ℝ}
    (horth : g (A 1) (A Complex.I) = 0) (hdiag : g (A 1) (A 1) = g (A Complex.I) (A Complex.I))
    (hlam : lam = g (A 1) (A 1)) :
    ∀ v w : ℂ, g (A v) (A w) = lam * inner ℝ v w := by
  intro v w
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hAv : A v = v.re • A 1 + v.im • A Complex.I := by
    rw [hv, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have hAw : A w = w.re • A 1 + w.im • A Complex.I := by
    rw [hw, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have horth' : g (A Complex.I) (A 1) = 0 := by
    rw [hg_symm, horth]
  rw [hAv, hAw, hlam]
  simp only [map_add, map_smul, add_apply, smul_apply, horth, horth', hdiag]
  have hinner : inner ℝ v w = v.re * w.re + v.im * w.im := by
    simp [Complex.inner, Complex.mul_re, mul_comm]
  rw [hinner]
  ring

theorem inner_map_map_of_conformal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : ℂ →L[ℝ] V) {lam : ℝ} (horth : inner ℝ (A 1) (A Complex.I) = 0)
    (heq : ‖A 1‖ = ‖A Complex.I‖) (hlam : lam = ‖A 1‖ ^ 2) :
    ∀ v w : ℂ, inner ℝ (A v) (A w) = lam * inner ℝ v w := by
  intro v w
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hAv : A v = v.re • A 1 + v.im • A Complex.I := by
    rw [hv, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have hAw : A w = w.re • A 1 + w.im • A Complex.I := by
    rw [hw, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have horth' : inner ℝ (A Complex.I) (A 1) = 0 := by
    rw [real_inner_comm]
    exact horth
  have hsq : inner ℝ (A Complex.I) (A Complex.I) = inner ℝ (A 1) (A 1) := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, heq]
  rw [hAv, hAw, hlam]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, horth, horth',
    mul_zero, add_zero, zero_add, hsq, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
  have hinner : inner ℝ v w = v.re * w.re + v.im * w.im := by
    simp [Complex.inner, Complex.mul_re, mul_comm]
  rw [hinner]
  ring
end DifferentialGeometry.Analysis.InnerProductSpace
