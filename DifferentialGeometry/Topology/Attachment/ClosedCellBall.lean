module

public import DifferentialGeometry.Topology.Attachment.Defs
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set Metric

namespace DifferentialGeometry.Topology

theorem closedCell_three_mem_ball (x : ClosedCell 3) :
    (x : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (6 / 5) := by
  rw [mem_ball_zero_iff]
  have : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := x.2
  linarith

end DifferentialGeometry.Topology
