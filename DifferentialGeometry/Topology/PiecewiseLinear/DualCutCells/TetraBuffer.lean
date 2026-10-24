import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualTraces
import DifferentialGeometry.Topology.PiecewiseLinear.CompactPatchRecognition
import DifferentialGeometry.Topology.PiecewiseLinear.CompactResidualRecognition
import DifferentialGeometry.Topology.PiecewiseLinear.FiniteBallUnion
import DifferentialGeometry.Topology.PiecewiseLinear.GraphDualCellIncidence

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem isPLBall_residualCell_union_vertexCells
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (t : Finset E3) (ht : t ∈ K.faces) (htc : t.card = 4) :
    let L := restrict K (section34CompactGraphSkeleton K)
    IsPLBall 3 (closure (convexHull ℝ (t : Set E3) \
      (derivedNeighborhood M L).space) ∪
        ⋃ v ∈ (t : Set E3), (graphDualCell M L v).space) := by
  dsimp only
  let L := restrict K (section34CompactGraphSkeleton K)
  let t' : CompactSimplexIndex K 4 := ⟨t, ht, htc⟩
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hcard : ∀ e ∈ L.faces, e.card ≤ 2 :=
    fun _ he => card_le_two_of_mem_restrict_section34CompactGraphSkeleton he
  have hN : (derivedNeighborhood M L).space = compactDualNeighborhood M K :=
    (compactDualNeighborhood_eq_derivedNeighborhood M K hKM).symm
  have hR : closure (convexHull ℝ (t : Set E3) \ (derivedNeighborhood M L).space) =
      compactDualResidualCell M K t := by
    rw [hN]
    rfl
  change IsPLBall 3 (closure (convexHull ℝ (t : Set E3) \
      (derivedNeighborhood M L).space) ∪
        ⋃ v ∈ (t : Set E3), (graphDualCell M L v).space)
  rw [hR]
  have hvK (v : E3) (hv : v ∈ t) : {v} ∈ K.faces :=
    K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hvL (v : E3) (hv : v ∈ t) : {v} ∈ L.faces :=
    ⟨hvK v hv, convexHull_subset_section34CompactGraphSkeleton (hvK v hv) (by simp)⟩
  have hpair (v : E3) (hv : v ∈ t) (w : E3) (hw : w ∈ t) : {v, w} ⊆ t := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hv
    · exact hw
  have heK (v : E3) (hv : v ∈ t) (w : E3) (hw : w ∈ t) : {v, w} ∈ K.faces :=
    K.down_closed ht (hpair v hv w hw) (Finset.insert_nonempty _ _)
  have heL (v : E3) (hv : v ∈ t) (w : E3) (hw : w ∈ t) (hne : v ≠ w) :
      {v, w} ∈ L.faces :=
    ⟨heK v hv w hw, convexHull_subset_section34CompactGraphSkeleton (heK v hv w hw)
      (by rw [Finset.card_pair hne])⟩
  have hV (v : E3) (hv : v ∈ t) : IsPLBall 3 ((graphDualCell M L v).space) :=
    hM.isPLBall_graphDualCell M L hLM hcard (hvL v hv)
  have hVR (v : E3) (hv : v ∈ t) :
      IsPLBall 2 ((graphDualCell M L v).space ∩ compactDualResidualCell M K t) := by
    let w : CompactVertexIndex K K :=
      ⟨{v}, hvK v hv, by simp, (hvL v hv).2⟩
    let p : CompactPatchIndex K K :=
      ⟨(t', w), (Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hv)).trans
        (subset_convexHull ℝ _)⟩
    have hp : IsPLBall 2 (compactDualResidualCell M K t ∩ (graphDualCell M L v).space) := by
      simpa only [compactDualCutCell, compactDualVertexBall, p, w,
        Finset.centroid_singleton, id_eq] using isPLBall_compactDualCutCell_patch M K hKM p
    rwa [Set.inter_comm (compactDualResidualCell M K t) ((graphDualCell M L v).space)] at hp
  have hVV (v : E3) (hv : v ∈ t) (w : E3) (hw : w ∈ t) (hne : v ≠ w) :
      IsPLBall 2 ((graphDualCell M L v).space ∩ (graphDualCell M L w).space) := by
    let e : Finset E3 := {v, w}
    have heK' : e ∈ K.faces := by simpa only [e] using heK v hv w hw
    have heL' : e ∈ L.faces := by simpa only [e] using heL v hv w hw hne
    have hve : v ∈ e := by simp only [e, Finset.mem_insert, Finset.mem_singleton, true_or]
    have hwe : w ∈ e := by simp only [e, Finset.mem_insert, Finset.mem_singleton, or_true]
    rw [graphDualCell_space_inter_of_mem M L hLM hcard heL' hve hwe hne]
    exact hM.isPLBall_splittingDisk M (hKM heK') (k := 1)
      (by simpa only [e] using Finset.card_pair hne) (by decide)
  have hVRV (v : E3) (hv : v ∈ t) (w : E3) (hw : w ∈ t) (hne : v ≠ w) :
      IsPLBall 1 (((graphDualCell M L v).space ∩ compactDualResidualCell M K t) ∩
        (graphDualCell M L w).space) := by
    let e : Finset E3 := {v, w}
    have heK' : e ∈ K.faces := by simpa only [e] using heK v hv w hw
    have heL' : e ∈ L.faces := by simpa only [e] using heL v hv w hw hne
    have hve : v ∈ e := by simp only [e, Finset.mem_insert, Finset.mem_singleton, true_or]
    have hwe : w ∈ e := by simp only [e, Finset.mem_insert, Finset.mem_singleton, or_true]
    let ec : CompactEdgeIndex K K :=
      ⟨e, heK', by simpa only [e] using Finset.card_pair hne, heL'.2⟩
    let i : CompactEdgeArcIndex K K :=
      ⟨(t', ec), (Finset.coe_subset.mpr (hpair v hv w hw)).trans (subset_convexHull ℝ _)⟩
    obtain ⟨G, -, hG, hball⟩ := exists_subcomplex_compactDualEdgeArc M K hKM i
    have hiBall : IsPLBall 1 (compactDualCutCell M K hKM (.edgeArc i)) := hG ▸ hball
    change IsPLBall 1 (compactDualResidualCell M K t ∩
      (splittingDisk M e (hKM heK')).space) at hiBall
    have hI := graphDualCell_space_inter_of_mem M L hLM hcard heL' hve hwe hne
    have heq : ((graphDualCell M L v).space ∩ compactDualResidualCell M K t) ∩
        (graphDualCell M L w).space =
        compactDualResidualCell M K t ∩
          (splittingDisk M e (hKM heK')).space := by
      calc
        _ = compactDualResidualCell M K t ∩
            ((graphDualCell M L v).space ∩ (graphDualCell M L w).space) := by
          ext x
          simp only [mem_inter_iff]
          tauto
        _ = _ := congrArg (fun S : Set E3 => compactDualResidualCell M K t ∩ S) hI
    exact heq.symm ▸ hiBall
  exact isPLBall_union_iUnion_of_disk_intersections
    (isPLBall_compactDualResidualCell_tetrahedron M K hKM t') t
    (fun v => (graphDualCell M L v).space) hV hVR hVV hVRV
    (fun v hv w hw z hz hvw hvz hwz => graphDualCell_triple_inter_eq_empty M L hLM hcard
      (hvL v hv) (hvL w hw) (hvL z hz) hvw hvz hwz)

end DifferentialGeometry.Topology.PiecewiseLinear
