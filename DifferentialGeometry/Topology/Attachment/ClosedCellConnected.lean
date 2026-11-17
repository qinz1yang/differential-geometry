module

public import DifferentialGeometry.Topology.Attachment.Defs
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem isPreconnected_range_closedCell {Y : Type*} [TopologicalSpace Y]
    {φ : ClosedCell 2 → Y} (hφ : Continuous φ) :
    IsPreconnected (range φ) ∧ (range φ).Nonempty := by
  have hconv : Convex ℝ ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} : Set _) := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))
  let _ : PreconnectedSpace (ClosedCell 2) := Subtype.preconnectedSpace hconv.isPreconnected
  exact ⟨isPreconnected_range hφ, ⟨φ ⟨0, by simp⟩, mem_range_self _⟩⟩

end DifferentialGeometry.Topology
