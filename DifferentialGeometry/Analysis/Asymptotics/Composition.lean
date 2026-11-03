module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem eventually_forall_le_of_tendsto_zero_of_le
    {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (ha : Tendsto a atTop atTop) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ k in atTop, ∀ x : ℝ, a k ≤ x → f x ≤ epsilon := by
  intro epsilon hepsilon
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hf.eventually (eventually_le_nhds hepsilon))
  filter_upwards [ha.eventually_ge_atTop T] with k hk x hx
  exact hT x (hk.trans hx)

theorem eventually_le_of_tendsto_zero_of_le
    {f : ℝ → ℝ} {a x : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (ha : Tendsto a atTop atTop)
    (hx : ∀ k, a k ≤ x k) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ k in atTop, f (x k) ≤ epsilon := by
  intro epsilon hepsilon
  filter_upwards [eventually_forall_le_of_tendsto_zero_of_le hf ha epsilon hepsilon] with k hk
  exact hk (x k) (hx k)

end DifferentialGeometry.Analysis
