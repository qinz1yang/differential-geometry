module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

open Filter Topology
open scoped Topology

namespace DifferentialGeometry.Topology

theorem eventually_mem_and_pos {s : Set ℂ} (hs : IsOpen s) {z : ℂ} (hz : z ∈ s) {g : ℂ → ℝ}
    (hg : ContinuousAt g z) (hpos : 0 < g z) : ∀ᶠ u in 𝓝 z, u ∈ s ∧ 0 < g u :=
  Filter.Eventually.and (hs.mem_nhds hz) (hg.eventually (lt_mem_nhds hpos))

end DifferentialGeometry.Topology
