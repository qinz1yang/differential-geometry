module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleHalfSpaceApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleThirdPiece

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskChartsCycleThirdPieceApplications : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothCycleThirdPieceApplications : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

theorem not_mem_vertex_of_mem_boundaryImage_two {k₁ k₂ k₃ : Fin D.vertexCount} (h12 : k₁ ≠ k₂)
    (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) {x : W.Carrier} (hx1 : x ∈ (D.vertex k₁).boundaryImage)
    (hx2 : x ∈ (D.vertex k₂).boundaryImage) : x ∉ (D.vertex k₃).image := by
  intro hx3
  rw [Vertex.image_eq_range_piece] at hx3
  obtain ⟨q, rfl⟩ := hx3
  have hd13 : Disjoint (interior (D.vertex k₁).image)
      (interior (range (D.vertex k₃).piece.map)) := by
    rw [← Vertex.image_eq_range_piece]
    exact D.vertex_disjoint h13
  have hd23 : Disjoint (interior (D.vertex k₂).image)
      (interior (range (D.vertex k₃).piece.map)) := by
    rw [← Vertex.image_eq_range_piece]
    exact D.vertex_disjoint h23
  exact false_of_two_entering_and_piece finrank_euclideanSpace_fin (D.vertex k₃).piece.smooth
    (D.vertex k₃).piece.mfderiv_bijective q (Vertex.exists_entering hx1)
    (Vertex.exists_entering hx2) (D.vertex_disjoint h12) hd13 hd23

theorem rimChart_target_inter_iUnion_vertex (h : Fin D.handleCount) (b : Bool) :
    (D.rimChart h b).target ∩ ⋃ k, (D.vertex k).image =
      (D.rimChart h b).target ∩ (D.vertex (D.handleEnd h b)).image := by
  apply Subset.antisymm
  · rintro z ⟨hzT, hz⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    by_cases hke : k = D.handleEnd h b
    · exact ⟨hzT, hke ▸ hk⟩
    · exact (Set.disjoint_left.mp (D.disjoint_vertex_rimChart_target h b k hke) hk hzT).elim
  · rintro z ⟨hzT, hz⟩
    exact ⟨hzT, mem_iUnion.mpr ⟨_, hz⟩⟩

theorem region_trichotomy {x : W.Carrier} (hx : x ∈ D.circ.region) :
    x ∈ interior D.circ.region ∨
      (∃ κ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, κ ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
        ∀ᶠ y in 𝓝 (extChartAt W.model x x),
          ε * ‖y - extChartAt W.model x x‖ < κ (y - extChartAt W.model x x) →
            (extChartAt W.model x).symm y ∈ interior D.circ.region) ∨
      ∃ h b, x ∈ (fun z : ClosedCell 2 => (D.handle h).map (z, iccEnd b)) '' diskRim ∧
        x ∈ (D.rimChart h b).target := by
  obtain ⟨z, hz, rfl⟩ := hx
  rcases D.circ.depth_cases hz with h0 | ⟨l, hl, hother⟩ | ⟨k, hk⟩
  · exact Or.inl (D.circ.mem_interior_region_of_defining_neg z.2 h0)
  · exact Or.inr (Or.inl (D.circ.exists_entering z.2 hl hother))
  · obtain ⟨h, b, -, hrim, hT⟩ := D.exists_rimCircle_of_proj_eq_corner z.2 hk
    exact Or.inr (Or.inr ⟨h, b, hrim, hT⟩)

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
