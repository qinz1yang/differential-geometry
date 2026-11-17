module

public import DifferentialGeometry.Topology.Attachment.Defs

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology

namespace ClosedCell

theorem preconnectedSpace (n : ℕ) : PreconnectedSpace (DifferentialGeometry.Topology.ClosedCell n) := by
  have hconv : Convex ℝ ({x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1} : Set _) := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ))
  exact Subtype.preconnectedSpace hconv.isPreconnected

end ClosedCell

end DifferentialGeometry.Topology
