module

public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem mul_eq_mul_of_hasDerivAt_mul {ι κ : Type*} {a : ℝ → ℝ}
    {u : ι → ℝ → ℝ} {v : κ → ℝ → ℝ} {t₀ t₁ : ℝ}
    (hu : ∀ i, ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (u i) (a t * u i t) t)
    (hv : ∀ j, ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (v j) (-(a t) * v j t) t) :
    ∀ i j, ∀ t ∈ Set.Icc t₀ t₁, u i t * v j t = u i t₀ * v j t₀ := by
  intro i j t ht
  have hd : ∀ s ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun r => u i r * v j r) 0 s := by
    intro s hs
    have h := (hu i s hs).mul (hv j s hs)
    convert h using 1
    ring
  have hconst := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hd)
    fun s hs => (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt
  exact hconst t ht

end DifferentialGeometry.Analysis
