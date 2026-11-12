module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem finrank_range_fderiv_eq_one_of_norm_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (φ : ℝ → H) (a : ℝ) (hlow : ∀ v : ℝ, ‖v‖ ≤ ‖fderiv ℝ φ a v‖) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ φ a : ℝ →ₗ[ℝ] H)) = 1 := by
  have hinj : Function.Injective (fderiv ℝ φ a : ℝ →ₗ[ℝ] H) := by
    intro z w hzw
    have h := hlow (z - w)
    have hzw' : fderiv ℝ φ a z = fderiv ℝ φ a w := hzw
    rw [map_sub, hzw', sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have h := LinearMap.finrank_range_of_inj hinj
  rw [Module.finrank_self] at h
  exact h

end DifferentialGeometry.Analysis
