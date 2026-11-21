module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

noncomputable section

open Set Filter Function Metric Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

theorem bijective_fderiv_partialDiffeomorph
    (χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞) {x : ℂ} (hx : x ∈ χ.source) :
    Function.Bijective (fderiv ℝ (χ : ℂ → ℂ) x) := by
  have h := ((χ.isLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ hx).mfderivToContinuousLinearEquiv
    (by simp)).bijective
  change Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (χ : ℂ → ℂ) x) at h
  rw [mfderiv_eq_fderiv] at h
  exact h

end DifferentialGeometry.Geometry
