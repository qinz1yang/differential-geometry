module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import DifferentialGeometry.Analysis.Calculus.Variation.ParametricIntegral
public import Mathlib.Analysis.CStarAlgebra.Classes
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry

theorem hasDerivAt_deriv_setIntegral_of_smooth
    {K : Set ℂ} (hK : IsCompact K) {T : Set ℝ} {Ω : Set (ℝ × ℂ)}
    (hT : IsOpen T) (hΩ : IsOpen Ω) (hsub : T ×ˢ K ⊆ Ω)
    {f : ℝ × ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IntegrableOn (fun z => deriv (deriv (fun t => f (t, z))) t₀) K ∧
    IntegrableOn (fun z => deriv (fun t => f (t, z)) t₀) K ∧
    (∀ t ∈ T, HasDerivAt (fun s => ∫ z in K, f (s, z))
      (∫ z in K, deriv (fun s => f (s, z)) t) t) ∧
      HasDerivAt (deriv (fun t => ∫ z in K, f (t, z)))
        (∫ z in K, deriv (deriv (fun t => f (t, z))) t₀) t₀ := by
  haveI : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  obtain ⟨h1, h2, h3, h4⟩ :=
    DifferentialGeometry.Analysis.Integration.Measure.hasDerivAt_deriv_setIntegral_of_contDiffOn
      (volume : Measure ℂ) hK hT hΩ hsub hf ht₀
  exact ⟨h2, h1, h3, h4⟩

theorem second_deriv_nonneg_of_isLocalMin {a : ℝ → ℝ} {a₁ a₂ : ℝ}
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

theorem integral_second_nonneg_of_isLocalMin
    {K : Set ℂ} (hK : IsCompact K) {T : Set ℝ} {Ω : Set (ℝ × ℂ)}
    (hT : IsOpen T) (hΩ : IsOpen Ω) (hsub : T ×ˢ K ⊆ Ω)
    {f : ℝ × ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (h0 : (0 : ℝ) ∈ T) (C : ℝ)
    (hmin : IsLocalMin (fun t => C + ∫ z in K, f (t, z)) 0) :
    IntegrableOn (fun z => deriv (deriv (fun t => f (t, z))) 0) K ∧
    IntegrableOn (fun z => deriv (fun t => f (t, z)) 0) K ∧
    (∫ z in K, deriv (fun t => f (t, z)) 0 = 0) ∧
      0 ≤ ∫ z in K, deriv (deriv (fun t => f (t, z))) 0 := by
  haveI : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  obtain ⟨h1, h2, h3, h4⟩ :=
    DifferentialGeometry.Analysis.integral_deriv_eq_zero_and_second_deriv_nonneg_of_isLocalMin
      (volume : Measure ℂ) hK hT hΩ hsub hf h0 C hmin
  exact ⟨h2, h1, h3, h4⟩

end DifferentialGeometry.Geometry
