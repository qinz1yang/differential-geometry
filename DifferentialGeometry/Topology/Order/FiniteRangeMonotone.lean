module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DifferentialGeometry.Topology

theorem exists_left_neighborhood_const_of_monotone_finite_range {α : Type*}
    [LinearOrder α] {f : ℝ → α} {τ : ℝ} (hτ : 0 < τ)
    (hmono : MonotoneOn f (Set.Iio τ)) (hfin : (f '' Set.Iio τ).Finite) :
    ∃ ρ > 0, ∃ c, ∀ t, τ - ρ < t → t < τ → f t = c := by
  have hne : (Set.Iio τ).Nonempty := ⟨0, hτ⟩
  obtain ⟨t₀, ht₀, hmax⟩ := hfin.exists_maximalFor' f (Set.Iio τ) hne
  refine ⟨τ - t₀, sub_pos.mpr ht₀, f t₀, ?_⟩
  intro t hlt hτt
  have ht₀t : t₀ < t := by linarith
  have hle₁ : f t₀ ≤ f t := hmono ht₀ hτt ht₀t.le
  have hle₂ : f t ≤ f t₀ := hmax hτt hle₁
  exact le_antisymm hle₂ hle₁

end DifferentialGeometry.Topology
