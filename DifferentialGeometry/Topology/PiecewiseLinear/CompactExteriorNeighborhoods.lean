/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitDerivedCellBase
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphDualCellSubgraph
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactResidualRecognition
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactEdgeTraces
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactTriangleTraces
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplementLink
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexGeometry
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualStructure
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactPatchRecognition
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphDualCellIncidence
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactCellSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactFaceEnvelopes

@[expose] public section

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPLBall_union_iUnion_of_disk_intersections {ι : Type*} {R : Set E3}
    (hR : IsPLBall 3 R) (s : Finset ι) (A : ι → Set E3)
    (hA : ∀ i ∈ s, IsPLBall 3 (A i))
    (hAR : ∀ i ∈ s, IsPLBall 2 (A i ∩ R))
    (hAA : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsPLBall 2 (A i ∩ A j))
    (hARA : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsPLBall 1 ((A i ∩ R) ∩ A j))
    (htriple : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s,
      i ≠ j → i ≠ k → j ≠ k → (A i ∩ A j) ∩ A k = ∅) :
    IsPLBall 3 (R ∪ ⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hR
  | @insert i s hi ih =>
    have hm (j : ι) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hi' : i ∈ insert i s := Finset.mem_insert_self _ _
    have hij (j : ι) (hj : j ∈ s) : i ≠ j := fun h => hi (h.symm ▸ hj)
    have hprev := ih (fun j hj => hA j (hm j hj)) (fun j hj => hAR j (hm j hj))
      (fun j hj k hk hne => hAA j (hm j hj) k (hm k hk) hne)
      (fun j hj k hk hne => hARA j (hm j hj) k (hm k hk) hne)
      (fun j hj k hk l hl hjk hjl hkl =>
        htriple j (hm j hj) k (hm k hk) l (hm l hl) hjk hjl hkl)
    have hiBall := hA i hi'
    have hiSphere := hiBall.isPLSphere_frontier
    obtain ⟨K, hKfin, hKspace⟩ := hiSphere.isPolyhedron.exists_simplicialComplex
    let _ : Finite K.faces := hKfin.to_subtype
    have hKSphere : IsPLSphere 2 K.space := hKspace.symm ▸ hiSphere
    have hK : IsCombinatorialManifoldWithBoundary 2 K :=
      (IsPLSphere.isCombinatorialManifold (n := 1) hKSphere).isCombinatorialManifoldWithBoundary
    have hPK : A i ∩ R ⊆ K.space :=
      (hR.inter_subset_frontier_of_isPLBall (hAR i hi') (by decide)).trans hKspace.symm.subset
    let D : ι → Set E3 := fun j => A i ∩ A j
    have hD (j : ι) (hj : j ∈ s) : IsPLBall 2 (D j) :=
      hAA i hi' j (hm j hj) (hij j hj)
    have hDK (j : ι) (hj : j ∈ s) : D j ⊆ K.space :=
      ((hA j (hm j hj)).inter_subset_frontier_of_isPLBall (hD j hj) (by decide)).trans
        hKspace.symm.subset
    have hPD (j : ι) (hj : j ∈ s) : IsPLBall 1 ((A i ∩ R) ∩ D j) := by
      have heq : (A i ∩ R) ∩ D j = (A i ∩ R) ∩ A j := by
        ext x
        simp only [D, mem_inter_iff]
        tauto
      rw [heq]
      exact hARA i hi' j (hm j hj) (hij j hj)
    have hdis (j : ι) (hj : j ∈ s) (k : ι) (hk : k ∈ s) (hjk : j ≠ k) :
        Disjoint (D j) (D k) := by
      rw [Set.disjoint_left]
      intro x hxj hxk
      exact (eq_empty_iff_forall_notMem.mp
        (htriple i hi' j (hm j hj) k (hm k hk) (hij j hj) (hij k hk) hjk))
        x ⟨hxj, hxk.2⟩
    have hattach := hK.isPLBall_union_iUnion_of_pairwiseDisjoint_in_surface
      (hAR i hi') hPK s D hD hDK hPD hdis
    have hmeet : IsPLBall 2 (A i ∩ (R ∪ ⋃ j ∈ s, A j)) := by
      simpa only [inter_union_distrib_left, inter_iUnion, D] using hattach
    have hmeet' : IsPLBall 2 ((R ∪ ⋃ j ∈ s, A j) ∩ A i) := by
      simpa only [inter_comm] using hmeet
    have hball := isPLBall_union_of_inter_isPLBall_two hiBall hprev hmeet
      (hprev.inter_subset_frontier_of_isPLBall hmeet (by decide))
      (fun x hx => hiBall.inter_subset_frontier_of_isPLBall hmeet' (by decide) ⟨hx.2, hx.1⟩)
    simpa only [Finset.set_biUnion_insert, union_assoc, union_left_comm, union_comm] using hball

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem isPLBall_residualCell_union_vertexCells
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (t : Finset E3) (ht : t ∈ K.faces) (htc : t.card = 4) :
    let L := restrict K (compactGraphSkeleton K)
    IsPLBall 3 (closure (convexHull ℝ (t : Set E3) \
      (derivedNeighborhood M L).space) ∪
        ⋃ v ∈ (t : Set E3), (graphDualCell M L v).space) := by
  dsimp only
  let L := restrict K (compactGraphSkeleton K)
  let t' : CompactSimplexIndex K 4 := ⟨t, ht, htc⟩
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hcard : ∀ e ∈ L.faces, e.card ≤ 2 :=
    fun _ he => card_le_two_of_mem_restrict_compactGraphSkeleton he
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
    ⟨hvK v hv, convexHull_subset_compactGraphSkeleton (hvK v hv) (by simp)⟩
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
    ⟨heK v hv w hw, convexHull_subset_compactGraphSkeleton (heK v hv w hw)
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
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLBall.exists_isPLBall_subset_interior_avoiding_finite
    {A U F : Set E3} (hA : IsPLBall 3 A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hF : F.Finite) (hAF : Disjoint A F) :
    ∃ B, IsPLBall 3 B ∧ A ⊆ interior B ∧ B ⊆ U ∧ Disjoint B F := by
  classical
  have hU' : IsOpen (U \ F) := hU.sdiff hF.isClosed
  have hAU' : A ⊆ U \ F := fun x hx =>
    ⟨hAU hx, fun hxF => Set.disjoint_left.mp hAF hx hxF⟩
  obtain ⟨B, hB, hAB, hBU⟩ := hA.exists_isPLBall_subset_interior_of_isOpen hU' hAU'
  exact ⟨B, hB, hAB, hBU.trans sdiff_subset,
    Set.disjoint_left.mpr fun x hxB hxF => (hBU hxB).2 hxF⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem isPLBall_compactDualTetra_union_vertexCells
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (t : CompactSimplexIndex K 4) :
    let L := restrict K (compactGraphSkeleton K)
    IsPLBall 3 (compactDualResidualCell M K t.1 ∪
      ⋃ v ∈ (t.1 : Set E3), (graphDualCell M L v).space) := by
  dsimp only
  let L := restrict K (compactGraphSkeleton K)
  have hR : compactDualResidualCell M K t.1 =
      closure (convexHull ℝ (t.1 : Set E3) \ (derivedNeighborhood M L).space) := by
    unfold compactDualResidualCell
    rw [compactDualNeighborhood_eq_derivedNeighborhood M K hKM]
  rw [hR]
  exact isPLBall_residualCell_union_vertexCells M K hKM hM t.1 t.2.1 t.2.2

open Classical in
theorem compactDualTetra_union_vertexCells_eq
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (t : CompactSimplexIndex K 4) :
    let L := restrict K (compactGraphSkeleton K)
    compactDualResidualCell M K t.1 ∪ ⋃ v ∈ (t.1 : Set E3), (graphDualCell M L v).space =
      convexHull ℝ (t.1 : Set E3) ∪ ⋃ v ∈ (t.1 : Set E3), (graphDualCell M L v).space := by
  dsimp only
  let L := restrict K (compactGraphSkeleton K)
  apply Subset.antisymm
  · exact union_subset_union
      (closure_minimal sdiff_subset (t.1.finite_toSet.isCompact_convexHull ℝ).isClosed) subset_rfl
  · rintro x (hxt | hxV)
    · by_cases hxN : x ∈ compactDualNeighborhood M K
      · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxN
        have hvt : v ∈ t.1 := by
          by_contra hn
          exact (eq_empty_iff_forall_notMem.mp
            (graphDualCell_space_inter_convexHull_eq_empty L (hKM hv) (hKM t.2.1) hn))
            x ⟨hxv, hxt⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨v, hvt, hxv⟩)
      · exact Or.inl (subset_closure ⟨hxt, hxN⟩)
    · exact Or.inr hxV

open Classical in
theorem isPLBall_convexHull_union_graphDualCells
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (t : CompactSimplexIndex K 4) :
    let L := restrict K (compactGraphSkeleton K)
    IsPLBall 3 (convexHull ℝ (t.1 : Set E3) ∪
      ⋃ v ∈ (t.1 : Set E3), (graphDualCell M L v).space) := by
  dsimp only
  rw [← compactDualTetra_union_vertexCells_eq M K hKM t]
  exact isPLBall_compactDualTetra_union_vertexCells M K hKM hM t

open Classical in
theorem exists_compactTetraExteriorBuffer
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hKint : K.space ⊆ interior M.space) (t : CompactSimplexIndex K 4) :
    let L := restrict K (compactGraphSkeleton K)
    ∃ B : Set E3, IsPLBall 3 B ∧ B ⊆ interior M.space ∧
      (convexHull ℝ (t.1 : Set E3) ∪
        ⋃ v ∈ (t.1 : Set E3), (graphDualCell M L v).space) ⊆ interior B ∧
      Disjoint B (K.vertices \ (t.1 : Set E3)) := by
  let : DecidableEq E3 := Classical.decEq E3
  dsimp only
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  let L := restrict K (compactGraphSkeleton K)
  let A := convexHull ℝ (t.1 : Set E3) ∪
    ⋃ v ∈ (t.1 : Set E3), (graphDualCell M L v).space
  let F := K.vertices \ (t.1 : Set E3)
  have hA : IsPLBall 3 A := isPLBall_convexHull_union_graphDualCells M K hKM hM t
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hNint : (derivedNeighborhood M L).space ⊆ interior M.space :=
    derivedNeighborhood_space_subset_interior (n := 2) (by simp) hM hLM
      ((space_mono_of_faces_subset (restrict_faces_subset K _)).trans hKint)
  have hAint : A ⊆ interior M.space := union_subset
    ((K.convexHull_subset_space t.2.1).trans hKint)
    (iUnion₂_subset fun v _ => (graphDualCell_space_subset M L v).trans hNint)
  have hAF : Disjoint A F := by
    rw [Set.disjoint_left]
    rintro x (hxt | hxV) hxF
    · exact hxF.2 ((Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K) hxF.1 t.2.1).mp hxt)
    · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxV
      have hvK : {v} ∈ K.faces := K.down_closed t.2.1
        (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      have hvx : v ≠ x := fun h => hxF.2 (h ▸ hv)
      exact notMem_graphDualCell_space_of_ne L (hKM hvK) (hKM hxF.1) hvx hxv
  have hFfin : F.Finite := (SimplicialComplex.finite_vertices K).sdiff
  obtain ⟨B, hB, hAB, hBU, hBF⟩ :=
    hA.exists_isPLBall_subset_interior_avoiding_finite isOpen_interior hAint hFfin hAF
  exact ⟨B, hB, hBU, hAB, hBF⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLBall.isConnected_compl_image {P U : Set E3} (hP : IsPLBall 3 P)
    (hU : IsOpen U) {f : E3 → E3} (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hPU : P ⊆ U) : IsConnected (f '' P)ᶜ := by
  obtain ⟨g, hg⟩ := id hP
  have hcell : IsTopologicalCell 3 P :=
    ⟨hg.homeomorph.symm.trans
      (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm)⟩
  obtain ⟨φ⟩ := hcell.image_of_continuousOn_injOn (hf.mono hPU) (hinj.mono hPU)
  exact isConnected_compl_of_homeomorphClosedBall_of_isBicollared
    (by rw [← Module.finrank_eq_rank']; norm_num) φ
    (hP.isBicollared_frontier_image hU hf hinj hPU)

theorem IsPLBall.not_isBounded_connectedComponentIn_compl_of_subset_image
    {P U O : Set E3} (hP : IsPLBall 3 P) (hU : IsOpen U) {f : E3 → E3}
    (hf : ContinuousOn f U) (hinj : InjOn f U) (hPU : P ⊆ U) (hOP : O ⊆ f '' P)
    {y : E3} (hy : y ∉ f '' P) :
    ¬ Bornology.IsBounded (connectedComponentIn Oᶜ y) := by
  have hconn := hP.isConnected_compl_image hU hf hinj hPU
  have hsub : (f '' P)ᶜ ⊆ connectedComponentIn Oᶜ y :=
    hconn.isPreconnected.subset_connectedComponentIn hy (compl_subset_compl.mpr hOP)
  have hcpt : IsCompact (f '' P) :=
    hP.isPolyhedron.isCompact.image_of_continuousOn (hf.mono hPU)
  intro hb
  have huniv : Bornology.IsBounded (univ : Set E3) := by
    simpa only [union_compl_self] using hcpt.isBounded.union (hb.subset hsub)
  have hcptU : IsCompact (univ : Set E3) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_univ, huniv⟩
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace E3))
    (isCompact_univ_iff.mp hcptU)

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem compactExterior_of_ballBuffers
    (K : Geometry.SimplicialComplex ℝ E3) {V : Set E3} (hV : IsOpen V)
    {h : E3 → E3} (hh : ContinuousOn h V) (hinj : InjOn h V) (hKV : K.space ⊆ V)
    (tgtV : CompactVertexIndex K K → Set E3)
    (B : CompactSimplexIndex K 4 → Set E3)
    (hB : ∀ t, IsPLBall 3 (B t)) (hBV : ∀ t, B t ⊆ V)
    (htB : ∀ t, convexHull ℝ (t.1 : Set E3) ⊆ B t)
    (hBF : ∀ t, Disjoint (B t) (K.vertices \ (t.1 : Set E3)))
    (hwB : ∀ t w, Incident w.1 t.1 → tgtV w ⊆ h '' B t) :
    CompactExterior K K h tgtV (fun s => h '' convexHull ℝ (s.1 : Set E3)) := by
  intro t w hwt y hy
  have hobs : compactTetraObstacle tgtV
      (fun s => h '' convexHull ℝ (s.1 : Set E3)) t ⊆ h '' B t := by
    apply union_subset
    · refine iUnion₂_subset fun p hp => ?_
      exact hwB t p.1.2 (hp ▸ p.2)
    · refine iUnion₂_subset fun s hs => image_mono ?_
      exact (convexHull_min hs (convex_convexHull ℝ _)).trans (htB t)
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp w.2.2.1
  have hvK : v ∈ K.vertices := by
    change {v} ∈ K.faces
    rw [← hv]
    exact w.2.1
  have hvV : v ∈ V := hKV (K.convexHull_subset_space w.2.1
    (subset_convexHull ℝ _ (by rw [hv]; simp)))
  have hvt : v ∉ t.1 := by
    intro hvt
    apply hwt
    change (w.1 : Set E3) ⊆ convexHull ℝ (t.1 : Set E3)
    rw [hv, Finset.coe_singleton, singleton_subset_iff]
    exact subset_convexHull ℝ _ hvt
  have hyv : y = h v := by
    simpa only [hv, Finset.coe_singleton, image_singleton, mem_singleton_iff] using hy
  have hyB : y ∉ h '' B t := by
    rintro ⟨x, hx, hxy⟩
    have hxv : x = v := hinj (hBV t hx) hvV (hxy.trans hyv)
    exact Set.disjoint_left.mp (hBF t) (hxv ▸ hx) ⟨hvK, hvt⟩
  exact (hB t).not_isBounded_connectedComponentIn_compl_of_subset_image
    hV hh hinj (hBV t) hobs hyB

open Classical in
theorem exists_compactExteriorNeighborhoods
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hKint : K.space ⊆ interior M.space) {V : Set E3} (hV : IsOpen V)
    (hMV : M.space ⊆ V) {h : E3 → E3} (hh : ContinuousOn h V) (hinj : InjOn h V) :
    let L := restrict K (compactGraphSkeleton K)
    ∃ W : E3 → Set E3, (∀ v, IsOpen (W v)) ∧
      (∀ v ∈ K.vertices, h '' (graphDualCell M L v).space ⊆ W v) ∧
      ∀ f : E3 → E3, (∀ v ∈ K.vertices, f '' (graphDualCell M L v).space ⊆ W v) →
        CompactExterior K K h
          (compactVertexBallImage (compactDualCutCell M K hKM) f)
          (fun s => h '' convexHull ℝ (s.1 : Set E3)) := by
  let : DecidableEq E3 := Classical.decEq E3
  dsimp only
  let L := restrict K (compactGraphSkeleton K)
  let _ : Finite (CompactSimplexIndex K 4) :=
    finite_compactSimplexIndex ((Set.toFinite M.faces).subset hKM) 4
  choose B hB hBM hAB hBF using
    fun t => exists_compactTetraExteriorBuffer M K hM hKM hKint t
  have hBV (t : CompactSimplexIndex K 4) : B t ⊆ V :=
    (hBM t).trans (interior_subset.trans hMV)
  let W (v : E3) := ⋂ (t : CompactSimplexIndex K 4) (_ : v ∈ t.1),
    interior (h '' B t)
  refine ⟨W, fun v => isOpen_iInter_of_finite fun t =>
    isOpen_iInter_of_finite fun _ => isOpen_interior, ?_, ?_⟩
  · intro v _
    refine subset_iInter fun t => subset_iInter fun hvt => ?_
    rw [interior_image_eq_image_interior hV hh hinj (hBV t)]
    exact image_mono (fun x hx => hAB t (Or.inr (mem_iUnion₂.mpr ⟨v, hvt, hx⟩)))
  · intro f hf
    apply compactExterior_of_ballBuffers K hV hh hinj
      ((space_mono_of_faces_subset hKM).trans hMV) _ B hB hBV
    · intro t
      exact fun x hx => interior_subset (hAB t (Or.inl hx))
    · exact hBF
    · intro t w hwt
      let v := w.1.centroid ℝ id
      have hvK : v ∈ K.vertices := centroid_mem_vertices_compactVertexIndex w
      have hvw : v ∈ w.1 := by
        rw [← singleton_centroid_eq_compactVertexIndex w]
        exact Finset.mem_singleton_self _
      have hvt : v ∈ t.1 :=
        (Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K) hvK t.2.1).mp (hwt hvw)
      change f '' (graphDualCell M L v).space ⊆ h '' B t
      exact (hf v hvK).trans ((iInter_subset_of_subset t
        (iInter_subset_of_subset hvt subset_rfl)).trans interior_subset)

end DifferentialGeometry.Topology.PiecewiseLinear
