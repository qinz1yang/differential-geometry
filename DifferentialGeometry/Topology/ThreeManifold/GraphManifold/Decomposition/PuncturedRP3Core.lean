module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ProjectiveBallChartImage

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def rp3Chart : OrientedBallChart projectiveThreeSpaceLift.{0}.toClosedOrientedManifold :=
  Classical.choose exists_rp3OrientedBallChart

theorem rp3Chart_image :
    rp3Chart.chart '' ball (0 : E3) 1 = {y | 16 / 25 < rp3Height2 y} :=
  Classical.choose_spec exists_rp3OrientedBallChart

theorem rp3Core_range :
    range (Subtype.val : rp3Set → projectiveThreeSpaceLift.{0}.Carrier) =
      {x | x ∉ rp3Chart.chart '' ball (0 : E3) 1} := by
  rw [Subtype.range_coe, rp3Chart_image]
  ext y
  change rp3Defining y ≤ 0 ↔ ¬ 16 / 25 < rp3Height2 y
  unfold rp3Defining
  constructor
  · intro h
    linarith
  · intro h
    linarith [not_lt.1 h]

theorem rp3Set_ne_univ : rp3Set ≠ univ := by
  intro h
  have hmem : rp3Chart.chart 0 ∈ {y | 16 / 25 < rp3Height2 y} := by
    rw [← rp3Chart_image]
    exact ⟨0, mem_ball_self one_pos, rfl⟩
  have h2 : rp3Chart.chart 0 ∈ rp3Set := by
    rw [h]
    exact mem_univ _
  have h3 : rp3Height2 (rp3Chart.chart 0) - 16 / 25 ≤ 0 := h2
  have h4 : 16 / 25 < rp3Height2 (rp3Chart.chart 0) := hmem
  linarith

theorem rp3_frontier_nonempty : (frontier rp3Set).Nonempty :=
  nonempty_frontier_iff.2 ⟨(isConnected_rp3Set).nonempty, rp3Set_ne_univ⟩

def rp3Core : SelectedSmoothCore.{0, 0} rp3Set :=
  .puncturedRP3 rp3Solid rp3Chart Subtype.val rp3Solid.embedding rp3Core_range

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
