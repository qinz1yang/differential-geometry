module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Calculus.AffineInterval

@[expose] public section

open Set

namespace DifferentialGeometry.Geometry.Affine

theorem exists_Icc_eq_preimage_affine (s c a b : ℝ) (hs : s ≠ 0) :
    ∃ l r : ℝ, (fun z ↦ s * z + c) ⁻¹' Icc a b = Icc l r ∧
      r - l = (b - a) / |s| :=
  DifferentialGeometry.Analysis.exists_Icc_eq_preimage_affine s c a b hs

theorem exists_Icc_of_comparable_scales
    (α β a b B σ c : ℝ) (hβ : 0 < β)
    (hscale : β ≤ 2 * α) (hwidth : 1 ≤ b - a) (herror : B ≤ α / 4)
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ l r : ℝ, (fun z ↦ σ * (β * z) + c) ⁻¹' Icc (α * a + B) (α * b - B) = Icc l r ∧
      1 / 4 ≤ r - l := by
  have hα : 0 < α := by linarith only [hβ, hscale]
  have hs : σ * β ≠ 0 := by
    rcases hσ with rfl | rfl <;> simp [hβ.ne']
  obtain ⟨l, r, heq, hlen⟩ :=
    DifferentialGeometry.Analysis.exists_Icc_eq_preimage_affine (σ * β) c
      (α * a + B) (α * b - B) hs
  have habs : |σ * β| = β := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos hβ]
  refine ⟨l, r, ?_, ?_⟩
  · simpa only [mul_assoc] using heq
  · rw [hlen, habs]
    apply (le_div_iff₀ hβ).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hwidth hα.le, hscale, herror]

end DifferentialGeometry.Geometry.Affine
