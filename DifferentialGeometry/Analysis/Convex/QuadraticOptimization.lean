module

public import DifferentialGeometry.Analysis.Convex.Optimization

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Convex

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem exists_bilinForm_eq_of_nonneg_quadratic
    (B : ι → ι → ℝ) (hB : ∀ a b, B a b = B b a)
    (dR : ι → ℝ) (c : ℝ)
    (h : ∀ z : ι → ℝ, 0 ≤ c + 2 * (∑ a, dR a * z a) +
      2 * (∑ a, ∑ b, B a b * z a * z b)) :
    ∃ Y : ι → ℝ,
      (∀ a, ∑ b, B a b * Y b = dR a) ∧
      (∀ Z : ι → ℝ, (∀ a, ∑ b, B a b * Z b = dR a) →
        (∑ a, ∑ b, B a b * Z a * Z b) =
          (∑ a, ∑ b, B a b * Y a * Y b)) ∧
      0 ≤ c - (1 / 2 : ℝ) * (∑ a, ∑ b, B a b * Y a * Y b) := by
  simpa only [DifferentialGeometry.Analysis.Convex.ricciCovectorPairing,
    DifferentialGeometry.Analysis.Convex.ricciQuadratic] using
    DifferentialGeometry.Analysis.Convex.hamilton_trace_semidefinite_optimized_of_symmetric
      c B dR hB h

end DifferentialGeometry.Analysis.Convex

end
