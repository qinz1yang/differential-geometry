module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem upperSemicontinuousWithinAt_value_function_of_continuous_action
    {X : Type*}
    (Φ : ℝ → (ℝ → X) → X → ℝ) (P : ℝ → (ℝ → X) → X → Prop)
    (κ : (ℝ → X) → ℝ → ℝ → X) (τ₀ : ℝ) (y : X)
    (hne : ∃ γ : ℝ → X, P τ₀ γ y)
    (hκ0 : ∀ γ, P τ₀ γ y → κ γ τ₀ = γ)
    (hκP : ∀ γ, P τ₀ γ y → ∀ᶠ τ in 𝓝[Ioc 0 τ₀] τ₀, P τ (κ γ τ) y)
    (hκc : ∀ γ, P τ₀ γ y →
      Tendsto (fun τ : ℝ => Φ τ (κ γ τ) y) (𝓝[Ioc 0 τ₀] τ₀) (𝓝 (Φ τ₀ (κ γ τ₀) y)))
    (hbd : ∀ᶠ τ in 𝓝[Ioc 0 τ₀] τ₀,
      BddBelow {r : ℝ | ∃ γ : ℝ → X, P τ γ y ∧ Φ τ γ y = r}) :
    UpperSemicontinuousWithinAt
      (fun τ : ℝ => sInf {r : ℝ | ∃ γ : ℝ → X, P τ γ y ∧ Φ τ γ y = r})
      (Ioc 0 τ₀) τ₀ := by
  rw [upperSemicontinuousWithinAt_iff]
  intro A hA
  have hne0 : ({r : ℝ | ∃ γ : ℝ → X, P τ₀ γ y ∧ Φ τ₀ γ y = r}).Nonempty := by
    obtain ⟨γ, hγ⟩ := hne
    exact ⟨Φ τ₀ γ y, γ, hγ, rfl⟩
  obtain ⟨a, ⟨γ, hγ, rfl⟩, haA⟩ := exists_lt_of_csInf_lt hne0 hA
  have h0 : Φ τ₀ (κ γ τ₀) y < A := by
    rw [hκ0 γ hγ]
    exact haA
  have hlt : ∀ᶠ τ in 𝓝[Ioc 0 τ₀] τ₀, Φ τ (κ γ τ) y < A :=
    (hκc γ hγ).eventually (Iio_mem_nhds h0)
  filter_upwards [hlt, hκP γ hγ, hbd] with τ hτA hτP hτbd
  exact (csInf_le hτbd ⟨κ γ τ, hτP, rfl⟩).trans_lt hτA

end DifferentialGeometry.Analysis
