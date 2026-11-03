module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleHalfSpace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimQuadrant

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskChartsG1A : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothG1A : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

variable {W : CompactCarrier.{u}}

theorem Vertex.mem_interior_image_iff {v : Vertex W} {x : W.Carrier} (hx : x ∈ v.image)
    (hxW : x ∈ W.interior) : x ∈ interior v.image ↔ x ∉ v.boundaryImage := by
  rw [Vertex.image_eq_range_piece] at hx ⊢
  obtain ⟨q, rfl⟩ := hx
  rw [PieceEmbedding.map_mem_interior_range_iff hxW]
  constructor
  · rintro hq ⟨q', hq', hqq'⟩
    rw [v.piece.injective hqq'] at hq'
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).mp hq hq'
  · intro hq
    rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hb => hq ⟨q, hb, rfl⟩

theorem Vertex.boundaryImage_inter_interior_subset (v : Vertex W) :
    v.boundaryImage ∩ interior v.image ⊆ (W.interior : Set W.Carrier)ᶜ := by
  rintro x ⟨hxb, hxi⟩ hxW
  have hx : x ∈ v.image := interior_subset hxi
  exact ((Vertex.mem_interior_image_iff hx hxW).mp hxi) hxb

theorem EdgeHandle.endDisk_disjoint_interior (H : EdgeHandle W) (b : Bool) :
    Disjoint (H.endDisk b) (_root_.interior (range H.map)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩
  apply H.map_not_mem_interior_range
  rw [handle_isBoundaryPoint_iff]
  cases b <;> simp

theorem EdgeHandle.vertical_disjoint_interior (H : EdgeHandle W) :
    Disjoint H.vertical (_root_.interior (range H.map)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
  apply H.map_not_mem_interior_range
  rw [handle_isBoundaryPoint_iff]
  exact Or.inl hp

theorem Vertex.exists_entering {v : Vertex W} {x : W.Carrier} (hx : x ∈ v.boundaryImage) :
    ∃ κ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, κ ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 (extChartAt W.model x x),
        ε * ‖y - extChartAt W.model x x‖ < κ (y - extChartAt W.model x x) →
          (extChartAt W.model x).symm y ∈ interior v.image := by
  obtain ⟨q, hq, rfl⟩ := hx
  rw [Vertex.image_eq_range_piece]
  exact v.piece.toPieceFold.exists_entering hq

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
