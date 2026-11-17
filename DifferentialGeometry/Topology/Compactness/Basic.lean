module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem exists_coordinate_bound_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ R : ℝ, ∀ p ∈ K, |p.1| ≤ R := by
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_closedBall 0
  refine ⟨R, fun p hp => ?_⟩
  have h := hR (mem_image_of_mem Prod.fst hp)
  rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h

end DifferentialGeometry.Topology
