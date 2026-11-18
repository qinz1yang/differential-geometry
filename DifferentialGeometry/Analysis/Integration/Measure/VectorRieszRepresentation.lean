/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.Integration.Measure.Radon.PolarRepresentation

@[expose] public section

open MeasureTheory Set
open scoped CompactlySupported

namespace DifferentialGeometry.Analysis.Measure

theorem riesz_representation_vector
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (L : C_c(X, H) →ₗ[ℝ] ℝ)
    (hL : ∀ K : Set X, IsCompact K →
      BddAbove (L '' {f : C_c(X, H) | (∀ x, ‖f x‖ ≤ 1) ∧ tsupport f ⊆ K})) :
    ∃ μ : OuterMeasure X, IsRadonOuterMeasure μ ∧ ∃ ν : X → H,
      Measurable[μ.caratheodory, borel H] ν ∧ (∀ᵐ x ∂μ, ‖ν x‖ = 1) ∧
      ∀ f : C_c(X, H), L f =
        ∫ x, inner ℝ (f x) (ν x) ∂(@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl) := by
  obtain ⟨μ, hμ, ν, hν, hunit, hrep⟩ := riesz_representation L hL
  refine ⟨μ, hμ, ν, hν, ?_, hrep⟩
  rw [ae_iff] at hunit ⊢
  rwa [hμ.toCaratheodoryMeasure_apply_all] at hunit

end DifferentialGeometry.Analysis.Measure
