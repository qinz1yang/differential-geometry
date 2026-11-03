module

public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis

theorem injOn_of_norm_fderivWithin_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : Convex ℝ s)
    {f : E → F} {f' : E → E →L[ℝ] F} (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    {L : E →L[ℝ] F} {c : ℝ} (hc : 0 < c) (hL : ∀ v, c * ‖v‖ ≤ ‖L v‖)
    (hclose : ∀ z ∈ s, ‖f' z - L‖ ≤ c / 2) : InjOn f s := by
  intro z₁ hz₁ z₂ hz₂ he
  have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' hf hclose hz₁ hz₂
  rw [he, sub_self, zero_sub, norm_neg] at h
  have h2 := hL (z₂ - z₁)
  have : ‖z₂ - z₁‖ = 0 := by nlinarith [norm_nonneg (z₂ - z₁)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

end DifferentialGeometry.Analysis
