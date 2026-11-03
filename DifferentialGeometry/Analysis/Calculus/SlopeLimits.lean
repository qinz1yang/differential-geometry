module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_div_eq_zero_of_eventually_eq_zero {A : ℝ → ℝ} {c : ℝ}
    (hA : ∀ᶠ h in 𝓝[>] (0 : ℝ), A h = 0)
    (ht : Tendsto (fun h : ℝ => A h / h) (𝓝[>] (0 : ℝ)) (𝓝 c)) : c = 0 := by
  have h0 : Tendsto (fun h : ℝ => A h / h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hA.mono fun h hh => by simp only [hh, zero_div])
  exact tendsto_nhds_unique ht h0

end DifferentialGeometry.Analysis
