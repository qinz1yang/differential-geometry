module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private theorem second_deriv_nonneg_of_isLocalMin_aux {a : ℝ → ℝ} {a₁ a₂ : ℝ}
    (hmin : IsLocalMin a 0) (h1 : HasDerivAt a a₁ 0) (h2 : HasDerivAt (deriv a) a₂ 0) :
    a₁ = 0 ∧ 0 ≤ a₂ := by
  have hz : deriv a 0 = 0 := hmin.deriv_eq_zero
  refine ⟨by rw [← h1.deriv, hz], ?_⟩
  by_contra hneg
  replace hneg := not_le.mp hneg
  have hdd : deriv (deriv a) 0 < 0 := by rw [h2.deriv]; exact hneg
  have hmax : IsLocalMax a 0 := isLocalMax_of_deriv_deriv_neg hdd hz h1.continuousAt
  have hconst : a =ᶠ[𝓝 0] fun _ => a 0 := by
    filter_upwards [hmin, hmax] with t ht1 ht2
    exact le_antisymm ht2 ht1
  have hd1 : deriv a =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    have := hconst.deriv
    simpa only [deriv_const'] using this
  have : deriv (deriv a) 0 = 0 := by
    rw [hd1.deriv_eq]
    simp
  linarith

theorem integral_deriv_eq_zero_and_second_deriv_nonneg_of_isLocalMin
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
    (μ : Measure X) {K : Set X} (hK : IsCompact K) [IsFiniteMeasure (μ.restrict K)]
    {T : Set ℝ} {Ω : Set (ℝ × X)}
    (hT : IsOpen T) (hΩ : IsOpen Ω) (hsub : T ×ˢ K ⊆ Ω)
    {f : ℝ × X → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (h0 : (0 : ℝ) ∈ T) (C : ℝ)
    (hmin : IsLocalMin (fun t => C + ∫ x in K, f (t, x) ∂μ) 0) :
    IntegrableOn (fun x => deriv (fun t => f (t, x)) 0) K μ ∧
    IntegrableOn (fun x => deriv (deriv (fun t => f (t, x))) 0) K μ ∧
    (∫ x in K, deriv (fun t => f (t, x)) 0 ∂μ = 0) ∧
      0 ≤ ∫ x in K, deriv (deriv (fun t => f (t, x))) 0 ∂μ := by
  obtain ⟨hi1, hi2, hfirst, hsecond⟩ :=
    DifferentialGeometry.Analysis.Integration.Measure.hasDerivAt_deriv_setIntegral_of_contDiffOn
      μ hK hT hΩ hsub hf h0
  have h1 := (hfirst 0 h0).const_add C
  have h2 : HasDerivAt (deriv (fun t => C + ∫ x in K, f (t, x) ∂μ))
      (∫ x in K, deriv (deriv (fun t => f (t, x))) 0 ∂μ) 0 := by
    have hderiv : deriv (fun t => C + ∫ x in K, f (t, x) ∂μ) =
        deriv (fun t => ∫ x in K, f (t, x) ∂μ) :=
      funext (fun t => deriv_const_add C)
    rw [hderiv]
    exact hsecond
  obtain ⟨e1, e2⟩ := second_deriv_nonneg_of_isLocalMin_aux hmin h1 h2
  exact ⟨hi1, hi2, e1, e2⟩

end DifferentialGeometry.Analysis
