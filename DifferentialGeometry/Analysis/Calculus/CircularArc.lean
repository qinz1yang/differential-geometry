module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex

namespace DifferentialGeometry.Analysis

private theorem hasDerivAt_of_shift {g : ℝ → ℝ} {x D : ℝ}
    (h : HasDerivAt (fun t => g (x + t)) D 0) : HasDerivAt g D x := by
  have h' : HasDerivAt (fun t => g (x + t)) D (x - x) := by rwa [sub_self]
  have := h'.comp_sub_const x x
  simpa using this

theorem strictMonoOn_angle {c w : ℂ} {Θ : ℂ → ℝ} {a b : ℝ}
    (hcont : ∀ φ ∈ Set.Icc a b, ContinuousAt Θ (c + w * exp ((φ : ℂ) * I)))
    (hder : ∀ φ ∈ Set.Ioo a b, ∃ D, 0 < D ∧
      HasDerivAt (fun t : ℝ => Θ (c + w * exp (((φ + t : ℝ) : ℂ) * I))) D 0) :
    StrictMonoOn (fun φ : ℝ => Θ (c + w * exp ((φ : ℂ) * I))) (Set.Icc a b) := by
  have hγ : Continuous fun φ : ℝ => c + w * exp ((φ : ℂ) * I) := by fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun φ hφ => ((hcont φ hφ).comp (f := fun φ : ℝ => c + w * exp ((φ : ℂ) * I))
      hγ.continuousAt).continuousWithinAt)
    (fun φ hφ => ?_)
  rw [interior_Icc] at hφ
  obtain ⟨D, hD, h⟩ := hder φ hφ
  have hshift : HasDerivAt
      (fun t : ℝ => (fun ψ : ℝ => Θ (c + w * exp ((ψ : ℂ) * I))) (φ + t)) D 0 := h
  rw [(hasDerivAt_of_shift hshift).deriv]
  exact hD

theorem strictAntiOn_angle {c w : ℂ} {Θ : ℂ → ℝ} {a b : ℝ}
    (hcont : ∀ φ ∈ Set.Icc a b, ContinuousAt Θ (c + w * exp ((φ : ℂ) * I)))
    (hder : ∀ φ ∈ Set.Ioo a b, ∃ D, D < 0 ∧
      HasDerivAt (fun t : ℝ => Θ (c + w * exp (((φ + t : ℝ) : ℂ) * I))) D 0) :
    StrictAntiOn (fun φ : ℝ => Θ (c + w * exp ((φ : ℂ) * I))) (Set.Icc a b) := by
  have hγ : Continuous fun φ : ℝ => c + w * exp ((φ : ℂ) * I) := by fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun φ hφ => ((hcont φ hφ).comp (f := fun φ : ℝ => c + w * exp ((φ : ℂ) * I))
      hγ.continuousAt).continuousWithinAt)
    (fun φ hφ => ?_)
  rw [interior_Icc] at hφ
  obtain ⟨D, hD, h⟩ := hder φ hφ
  have hshift : HasDerivAt
      (fun t : ℝ => (fun ψ : ℝ => Θ (c + w * exp ((ψ : ℂ) * I))) (φ + t)) D 0 := h
  rw [(hasDerivAt_of_shift hshift).deriv]
  exact hD

end DifferentialGeometry.Analysis
