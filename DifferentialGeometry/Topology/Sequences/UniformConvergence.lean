module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem tendsto_sub_of_tendstoUniformlyOn {α : Type*} {F : ℕ → α → ℝ} {f : α → ℝ} {s : Set α}
    (hF : TendstoUniformlyOn F f atTop s) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {z : ℕ → α}
    (hz : ∀ k, z k ∈ s) : Tendsto (fun k => F (σ k) (z k) - f (z k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (hσ.eventually (Metric.tendstoUniformlyOn_iff.mp hF ε hε))
  refine ⟨k₀, fun k hk => ?_⟩
  have h := hk₀ k hk (z k) (hz k)
  rw [Real.dist_eq] at h
  rwa [Real.dist_eq, sub_zero, abs_sub_comm]

end DifferentialGeometry.Topology
