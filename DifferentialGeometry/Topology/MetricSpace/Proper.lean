module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

open Set Metric Topology

namespace DifferentialGeometry.Topology

theorem isCompact_closure_of_isPreconnected_of_disjoint_sphere
    {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    {C : Set V} (hC : IsPreconnected C) {c : V} (hc : c ∈ C) {R : ℝ}
    (hcR : ‖c‖ < R) (havoid : Disjoint C (sphere (0 : V) R)) :
    IsCompact (closure C) := by
  have hbound : C ⊆ closedBall (0 : V) R := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by
      by_contra h
      have hRx : R < ‖x‖ := lt_of_not_ge h
      obtain ⟨y, hyC, hyR⟩ := hC.intermediate_value hc hx continuous_norm.continuousOn
        ⟨le_of_lt hcR, le_of_lt hRx⟩
      exact (Set.disjoint_left.mp havoid) hyC (by simpa [mem_sphere_iff_norm] using hyR)
    simpa [mem_closedBall, dist_zero_right] using hxR
  exact (isBounded_closedBall.subset hbound).isCompact_closure

end DifferentialGeometry.Topology
