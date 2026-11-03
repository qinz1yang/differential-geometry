module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_pos_eventually_le_of_continuousAt {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {x : X} (hf : ContinuousAt f x) (hx : 0 < f x) :
    ∃ c > 0, ∀ᶠ y in 𝓝 x, c ≤ f y := by
  refine ⟨f x / 2, half_pos hx, ?_⟩
  filter_upwards [(tendsto_order.1 hf).1 (f x / 2) (half_lt_self hx)] with y hy
  exact hy.le

end DifferentialGeometry.Topology
