import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ProjectiveBallChartImageFXR

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def rp3Chart_FXR : OrientedBallChart projectiveThreeSpaceLift.{0}.toClosedOrientedManifold :=
  Classical.choose exists_rp3OrientedBallChart_FXR

theorem rp3Chart_image_FXR :
    rp3Chart_FXR.chart '' ball (0 : E3) 1 = {y | 16 / 25 < rp3Height2_FXR y} :=
  Classical.choose_spec exists_rp3OrientedBallChart_FXR

theorem rp3Core_range_FXR :
    range (Subtype.val : rp3Set_FXR → projectiveThreeSpaceLift.{0}.Carrier) =
      {x | x ∉ rp3Chart_FXR.chart '' ball (0 : E3) 1} := by
  rw [Subtype.range_coe, rp3Chart_image_FXR]
  ext y
  change rp3Defining_FXR y ≤ 0 ↔ ¬ 16 / 25 < rp3Height2_FXR y
  unfold rp3Defining_FXR
  constructor
  · intro h
    linarith
  · intro h
    linarith [not_lt.1 h]

theorem rp3Set_ne_univ_FXR : rp3Set_FXR ≠ univ := by
  intro h
  have hmem : rp3Chart_FXR.chart 0 ∈ {y | 16 / 25 < rp3Height2_FXR y} := by
    rw [← rp3Chart_image_FXR]
    exact ⟨0, mem_ball_self one_pos, rfl⟩
  have h2 : rp3Chart_FXR.chart 0 ∈ rp3Set_FXR := by
    rw [h]
    exact mem_univ _
  have h3 : rp3Height2_FXR (rp3Chart_FXR.chart 0) - 16 / 25 ≤ 0 := h2
  have h4 : 16 / 25 < rp3Height2_FXR (rp3Chart_FXR.chart 0) := hmem
  linarith

theorem rp3_frontier_nonempty_FXR : (frontier rp3Set_FXR).Nonempty :=
  nonempty_frontier_iff.2 ⟨(isConnected_rp3Set_FXR).nonempty, rp3Set_ne_univ_FXR⟩

def rp3Core74_FXR : SelectedSmoothCore74.{0, 0} rp3Set_FXR :=
  .puncturedRP3 rp3Solid_FXR rp3Chart_FXR Subtype.val rp3Solid_FXR.embedding rp3Core_range_FXR

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
