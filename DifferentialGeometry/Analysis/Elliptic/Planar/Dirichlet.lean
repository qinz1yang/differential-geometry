module

public import DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenfunctionComplexNorm

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem planar_components_of_single {N : TopologicalSpace.Opens ℂ} {Ω : Set ℂ}
    (hΩ : Ω ⊆ (N : Set ℂ)) {w : ℂ → ℝ} (hw : ContinuousOn w (N : Set ℂ)) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω)
    (h : 0 ≤ ∫ x in Ω, (‖fderiv ℝ ψ x‖ ^ 2 + w x * ψ x ^ 2)) :
    0 ≤ (∫ x in Ω, ((fderiv ℝ ψ x 1) ^ 2 + (fderiv ℝ ψ x Complex.I) ^ 2)) +
      ∫ x in Ω, w x * ψ x ^ 2 := by
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_norm_form N.isOpen hΩ hw hψ hc
    hs] at h
  exact h

end DifferentialGeometry.Analysis
