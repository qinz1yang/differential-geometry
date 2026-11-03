module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section

open Filter MeasureTheory

namespace DifferentialGeometry.MeasureTheory

theorem measure_eq_zero_or_compl_eq_zero_of_invariant_factor
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : X → Y) (μ : Measure X) (ν : Measure Y)
    (hπm : Measurable π)
    (hπ : ∀ U, MeasurableSet U → (ν U = 0 ↔ μ (π ⁻¹' U) = 0))
    (T : ℝ → X → X) (S : ℝ → Y → Y)
    (hcomm : ∀ t, π ∘ T t = S t ∘ π)
    (hT : ∀ V, MeasurableSet V → (∀ t, T t ⁻¹' V =ᵐ[μ] V) → μ V = 0 ∨ μ Vᶜ = 0)
    {U : Set Y} (hU : MeasurableSet U) (hUinv : ∀ t, S t ⁻¹' U = U) :
    ν U = 0 ∨ ν Uᶜ = 0 := by
  have hpre : MeasurableSet (π ⁻¹' U) := hπm hU
  have hinv : ∀ t, T t ⁻¹' (π ⁻¹' U) =ᵐ[μ] π ⁻¹' U := by
    intro t
    apply EventuallyEq.of_eq
    ext x
    change π (T t x) ∈ U ↔ π x ∈ U
    rw [show π (T t x) = S t (π x) by
      simpa only [Function.comp_apply] using congrFun (hcomm t) x]
    change π x ∈ S t ⁻¹' U ↔ π x ∈ U
    rw [hUinv t]
  rcases hT (π ⁻¹' U) hpre hinv with h | h
  · exact Or.inl ((hπ U hU).mpr h)
  · exact Or.inr ((hπ Uᶜ hU.compl).mpr (by simpa only [Set.preimage_compl] using h))

end DifferentialGeometry.MeasureTheory
