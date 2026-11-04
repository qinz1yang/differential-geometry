module

public import DifferentialGeometry.Geometry.Comparison.ExactDirectionDimension

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_global_integer_dimH_of_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {n : ℕ} (hdim : dimH (univ : Set X) ≤ n)
    (hlocal : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (univ : Set X) = m ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m := by
  obtain ⟨m, hmn, hglobal, hopen, _⟩ :=
    exists_global_exact_tangent_direction_dimH_of_local_comparison_and_dimH hcurves hdim hlocal
  exact ⟨m, hmn, hglobal, hopen⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
