import DifferentialGeometry.Topology.PiecewiseLinear.CompactCellSeparation
import DifferentialGeometry.Topology.PiecewiseLinear.GraphDualCellIncidence

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem graphDualCell_inter_eq_iUnion_splittingDisk
    (K L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ K.faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) {v w : E} (hv : {v} ∈ L.faces)
    (hw : {w} ∈ L.faces) (hvw : v ≠ w) :
    (graphDualCell K L v).space ∩ (graphDualCell K L w).space =
      ⋃ e : {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e ∧ w ∈ e},
        (splittingDisk K e.1 (hL e.2.1)).space := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hxv, hxw⟩
    obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex (graphDualCell K L v) hxv
    have huK := derivedNeighborhood_faces_subset K L (graphDualCell_faces_subset K L v hu)
    have huw := mem_faces_of_mem_openSimplex_of_mem_space
      ((graphDualCell_faces_subset K L w).trans (derivedNeighborhood_faces_subset K L))
      huK hxu hxw
    have he : {v, w} ∈ L.faces :=
      pair_mem_of_mem_graphDualCell_faces K L hL hcard hv hw hvw hu huw
    let e : {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e ∧ w ∈ e} :=
      ⟨{v, w}, he, Finset.card_pair hvw, by simp, by simp⟩
    refine mem_iUnion.mpr ⟨e, ?_⟩
    change x ∈ (splittingDisk K {v, w} (hL he)).space
    rw [← graphDualCell_space_inter K L hL hcard hvw he]
    exact ⟨hxv, hxw⟩
  · rintro x hx
    obtain ⟨e, hxe⟩ := mem_iUnion.mp hx
    have hsub : ({v, w} : Finset E) ⊆ e.1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact e.2.2.2.1
      · exact e.2.2.2.2
    have hee : ({v, w} : Finset E) = e.1 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hvw, e.2.2.1])
    have hpairL : ({v, w} : Finset E) ∈ L.faces := hee ▸ e.2.1
    have hxe' : x ∈ (splittingDisk K {v, w} (hL hpairL)).space := by
      simpa only [hee] using hxe
    rw [← graphDualCell_space_inter K L hL hcard hvw hpairL] at hxe'
    exact hxe'

open Classical in
theorem convexHull_union_iUnion_graphDualCell_eq_residual_union
    (K L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ K.faces)
    {t : Finset E} (ht : t ∈ K.faces) :
    closure (convexHull ℝ (t : Set E) \ (derivedNeighborhood K L).space) ∪
        ⋃ v ∈ (t : Set E), (graphDualCell K L v).space =
      convexHull ℝ (t : Set E) ∪ ⋃ v ∈ (t : Set E), (graphDualCell K L v).space := by
  classical
  apply Subset.antisymm
  · exact union_subset_union
      (closure_minimal sdiff_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed) subset_rfl
  · rintro x (hxt | hxV)
    · by_cases hxN : x ∈ (derivedNeighborhood K L).space
      · have hxU : x ∈ ⋃ v ∈ {v : E | {v} ∈ L.faces}, (graphDualCell K L v).space := by
          rwa [iUnion_graphDualCell_space K L hL]
        obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxU
        have hvt : v ∈ t := by
          by_contra hvnot
          exact (eq_empty_iff_forall_notMem.mp
            (graphDualCell_space_inter_convexHull_eq_empty L (hL hv) ht hvnot))
            x ⟨hxv, hxt⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨v, hvt, hxv⟩)
      · exact Or.inl (subset_closure (show x ∈ convexHull ℝ (t : Set E) \
          (derivedNeighborhood K L).space from ⟨hxt, hxN⟩))
    · exact Or.inr hxV

end DifferentialGeometry.Topology.PiecewiseLinear
