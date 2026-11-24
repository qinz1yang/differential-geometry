module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopPositiveGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRawRim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopPieceInteriors

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem loopHandleProjection_middle (y : ClosedCell 2 × Set.Icc (0 : ℝ) 1)
    (hd : (standardLoopBallHandleCycle.handle ⟨0, standardLoopBallHandleCycle.len_pos⟩).map y
      ∈ loopCircleDomain) :
    loopHandleDefining (loopCircleProjection
      ⟨(standardLoopBallHandleCycle.handle ⟨0, standardLoopBallHandleCycle.len_pos⟩).map y, hd⟩) =
    16*(1-‖y.1.val‖) := by
  let q : ModelSpace := (y.1.val,y.2.val)
  have hq := closedCell_mem_loopHandleChart_source y
  have he : loopHandleChart q =
      (standardLoopBallHandleCycle.handle ⟨0, standardLoopBallHandleCycle.len_pos⟩).map y :=
    loopHandleChart_handle y
  have hdc : loopHandleChart q ∈ loopCircleDomain := he.symm ▸ hd
  have ht : loopCircleSection (loopCircleProjection ⟨loopHandleChart q, hdc⟩)
      ∈ loopHandleChart.target := by
    rw [loopHandleRotation_section hq hdc]
    exact loopHandleChart.map_source (loopHandleRotation_source hq 1)
  have hp : loopHandleDefining (loopCircleProjection ⟨loopHandleChart q, hdc⟩) =
      16*(1-‖y.1.val‖) := by
    rw [loopHandleDefining_target ht,loopHandleRotation_inverse_norm hq hdc,
      loopHandleRotation_inverse_time hq hdc]
    change loopHandleProfile ‖y.1.val‖ y.2.val = _
    rw [loopHandleProfile_middle (by linarith [y.1.property])
      ⟨by linarith [y.2.property.1],by linarith [y.2.property.2]⟩]
  have hdom : (⟨loopHandleChart q, hdc⟩ : loopCircleDomain) =
      ⟨(standardLoopBallHandleCycle.handle ⟨0, standardLoopBallHandleCycle.len_pos⟩).map y, hd⟩ :=
    Subtype.ext he
  rwa [hdom] at hp

theorem loopBallDefining_positive_interior {z : loopCircleBase} (hp : 0 < loopBallDefining z) :
    loopCircleSection z ∈ interior (Set.range
      (standardLoopBallHandleCycle.ball ⟨0, standardLoopBallHandleCycle.len_pos⟩).map) := by
  have hh := loopBallDefining_positive hp
  have hm : loopCircleSection z ∈ loopBallPositive :=
    ⟨loopBallChart.symm (loopCircleSection z),hh.2,loopBallChart.right_inv hh.1⟩
  have hs : loopBallPositive ⊆ Set.range (standardLoopBallHandleCycle.ball
      ⟨0, standardLoopBallHandleCycle.len_pos⟩).map := by
    rintro p ⟨x,hx,he⟩
    exact ⟨⟨x,hx.le⟩,(loopBallChart_ball ⟨x,hx.le⟩).symm.trans he⟩
  apply interior_mono hs
  have hopen : IsOpen loopBallPositive :=
    loopBallChart.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (isOpen_lt continuous_norm continuous_const) (by
        intro x hx
        change ‖x‖ < 1 at hx
        change x ∈ loopBallChart.source
        rw [loopBallChart_source, mem_ball_zero_iff]
        exact lt_trans hx (by norm_num))
  rwa [hopen.interior_eq]

theorem loopHandleBall_intersection_face {p : SphereCarrier.{0}}
    (hh : p ∈ Set.range (standardLoopBallHandleCycle.handle
      ⟨0, standardLoopBallHandleCycle.len_pos⟩).map)
    (hb : p ∈ Set.range (standardLoopBallHandleCycle.ball
      ⟨0, standardLoopBallHandleCycle.len_pos⟩).map) : p ∈ loopBallWholeFace := by
  let k : Fin standardLoopBallHandleCycle.len := ⟨0, standardLoopBallHandleCycle.len_pos⟩
  have hi : p ∈ Set.range (standardLoopBallHandleCycle.handle k).map ∩
      Set.range (standardLoopBallHandleCycle.ball k).map := ⟨hh,hb⟩
  rw [standardLoopBallHandleCycle.handle_ball_inter k k] at hi
  have hrot : finRotate standardLoopBallHandleCycle.len k = k := standardLoopBallHandleCycle_fin_eq_zero _
  rw [hrot] at hi
  change p ∈ (standardLoopBallHandleCycle.ball k).map ''
    (𝓡∂ 3).boundary (standardLoopBallHandleCycle.ball k).Piece
  rcases hi with hstart | hend
  · exact standardLoopBallHandleCycle.start_face k hstart
  · have hf := standardLoopBallHandleCycle.end_face k hend
    rwa [hrot] at hf

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
