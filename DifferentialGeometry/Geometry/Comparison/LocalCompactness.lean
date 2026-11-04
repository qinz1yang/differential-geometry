module

public import DifferentialGeometry.Geometry.Comparison.FiniteDimensionalLocalCompactness

@[expose] public section

set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem exists_compact_closedBall_at_of_fourPointComparison
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω : Set X} (hΩ : IsOpen Ω) (hcomp : fourPointComparison 1 Ω)
    (hcomplete : ∀ z ∈ Ω, ∃ R : ℝ, 0 < R ∧ IsComplete (closedBall z R))
    {n : ℕ} (hn : 1 ≤ n) (hdim : dimH Ω ≤ n) {p : X} (hp : p ∈ Ω) :
    ∃ s : ℝ, 0 < s ∧ closedBall p s ⊆ Ω ∧ IsCompact (closedBall p s) := by
  have _ : 1 ≤ n := hn
  exact exists_compact_closedBall_of_local_rough_dimension
    hcurves hΩ hcomp hcomplete hdim hp

end DifferentialGeometry.Geometry.Comparison.Toponogov
