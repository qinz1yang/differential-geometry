/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CompactCellSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualIncidence
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualStructure
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphDualCellIncidence
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualCells
public import DifferentialGeometry.Topology.PiecewiseLinear.CyclicBallUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCombinatorialCycleTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactIncidentEdges

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactFaceTorus_compactDual_eq
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (f : E3 → E3) (s : CompactSimplexIndex K 3) :
    compactFaceTorus
      (compactVertexBallImage (compactDualCutCell M K hKM) f) s =
        f '' (⋃ v ∈ (s.1 : Set E3),
          (graphDualCell M (restrict K (compactGraphSkeleton K)) v).space) := by
  let : DecidableEq E3 := Classical.decEq E3
  apply Subset.antisymm
  · intro y hy
    obtain ⟨a, ha, hy⟩ := mem_iUnion₂.mp hy
    let w := a.1.2
    have hvK := centroid_mem_vertices_compactVertexIndex w
    have hvw : w.1.centroid ℝ id ∈ w.1 := by
      rw [← singleton_centroid_eq_compactVertexIndex w]
      simp only [Finset.centroid_singleton, id_eq, Finset.mem_singleton]
    have hws : Incident w.1 s.1 := ha ▸ a.2
    have hvs := (Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K) hvK s.2.1).mp (hws hvw)
    exact image_mono (subset_iUnion₂_of_subset (w.1.centroid ℝ id) hvs subset_rfl) hy
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    have hvK : {v} ∈ K.faces := K.down_closed s.2.1
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    let w : CompactVertexIndex K K := ⟨{v}, hvK, by simp,
      convexHull_subset_compactGraphSkeleton hvK (by simp)⟩
    let a : CompactArcIndex K K := ⟨(s, w), by
      change (({v} : Finset E3) : Set E3) ⊆ convexHull ℝ (s.1 : Set E3)
      rw [Finset.coe_singleton, singleton_subset_iff]
      exact subset_convexHull ℝ _ hv⟩
    refine mem_iUnion₂.mpr ⟨a, rfl, x, ?_, rfl⟩
    simpa only [compactDualCutCell, compactDualVertexBall, a, w,
      Finset.centroid_singleton, id_eq] using hxv

open Classical in
theorem isCombinatorialSolidTorus_image_iUnion_graphDualCells
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (s : CompactSimplexIndex K 3) {f : E3 → E3}
    (hf : IsPLHomeomorphOn f (compactDualNeighborhood M K)
      (f '' compactDualNeighborhood M K)) :
    IsCombinatorialSolidTorus (f '' (⋃ v ∈ (s.1 : Set E3),
      (graphDualCell M (restrict K (compactGraphSkeleton K)) v).space)) := by
  let : DecidableEq E3 := Classical.decEq E3
  let L := restrict K (compactGraphSkeleton K)
  let e : Fin 3 ≃ s.1 := (Fintype.equivFinOfCardEq (by simpa using s.2.2)).symm
  let v (i : Fin 3) : E3 := e i
  let C (i : Fin 3) := (graphDualCell M L (v i)).space
  have hv (i : Fin 3) : v i ∈ s.1 := (e i).2
  have hvK (i : Fin 3) : {v i} ∈ K.faces := K.down_closed s.2.1
    (Finset.singleton_subset_iff.mpr (hv i)) (Finset.singleton_nonempty _)
  have hvL (i : Fin 3) : {v i} ∈ L.faces :=
    ⟨hvK i, convexHull_subset_compactGraphSkeleton (hvK i) (by simp)⟩
  have hinj : Function.Injective v := fun i j hij => e.injective (Subtype.ext hij)
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hcard : ∀ t ∈ L.faces, t.card ≤ 2 :=
    fun _ ht => card_le_two_of_mem_restrict_compactGraphSkeleton ht
  have hCN (i : Fin 3) : C i ⊆ compactDualNeighborhood M K :=
    subset_iUnion₂_of_subset (v i) (hvK i) subset_rfl
  have hC (i : Fin 3) : IsPLBall 3 (C i) :=
    hM.isPLBall_graphDualCell M L hLM hcard (hvL i)
  have hCC (i j : Fin 3) (hij : i ≠ j) : IsPLBall 2 (C i ∩ C j) := by
    have hne : v i ≠ v j := fun h => hij (hinj h)
    have hpair : {v i, v j} ⊆ s.1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hv i
      · exact hv j
    have heK := K.down_closed s.2.1 hpair (Finset.insert_nonempty _ _)
    have heL : {v i, v j} ∈ L.faces := ⟨heK,
      convexHull_subset_compactGraphSkeleton heK (by rw [Finset.card_pair hne])⟩
    rw [show C i ∩ C j = (splittingDisk M {v i, v j} (hKM heK)).space from
      graphDualCell_space_inter M L hLM hcard hne heL]
    exact hM.isPLBall_splittingDisk M (hKM heK) (k := 1) (Finset.card_pair hne) (by decide)
  let D : Fin 3 → Set E3 := fun i => f '' C i
  have hD : ∀ i, IsPLBall 3 (D i) := by
    intro i
    exact (hC i).of_isPLHomeomorphOn (hf.restrict (hC i).isPolyhedron (hCN i))
  have hDD : ∀ i j : Fin 3, i ≠ j → IsPLBall 2 (D i ∩ D j) := by
    intro i j hij
    have hd := hCC i j hij
    dsimp only [D]
    rw [← hf.bijOn.injOn.image_inter (hCN i) (hCN j)]
    exact hd.of_isPLHomeomorphOn (hf.restrict hd.isPolyhedron
      (inter_subset_left.trans (hCN i)))
  have hDtriple : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      D i ∩ D j ∩ D k = ∅ := by
    intro i j k hij hik hjk
    dsimp only [D]
    rw [← hf.bijOn.injOn.image_inter (hCN i) (hCN j),
      ← hf.bijOn.injOn.image_inter (inter_subset_left.trans (hCN i)) (hCN k)]
    have htr := graphDualCell_triple_inter_eq_empty M L hLM hcard
      (hvL i) (hvL j) (hvL k) (fun h => hij (hinj h))
      (fun h => hik (hinj h)) (fun h => hjk (hinj h))
    change f '' ((C i ∩ C j) ∩ C k) = ∅
    rw [htr, image_empty]
  have hDconn : IsConnected (⋃ i : Fin 3, D i) := by
    apply IsConnected.iUnion_of_reflTransGen
    · exact fun i => (hD i).isConnected
    · intro i j
      by_cases hij : i = j
      · subst j
        exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (hDD i j hij).nonempty
  have hDdeg : ∀ i : Fin 3, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      (D i ∩ D j).Nonempty ∧ (D i ∩ D k).Nonempty ∧
      ∀ l, (D i ∩ D l).Nonempty → l = i ∨ l = j ∨ l = k := by
    intro i
    fin_cases i
    · refine ⟨1, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩
      · exact (hDD 0 1 (by decide)).nonempty
      · exact (hDD 0 2 (by decide)).nonempty
      · intro l
        fin_cases l <;> simp
    · refine ⟨0, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩
      · exact (hDD 1 0 (by decide)).nonempty
      · exact (hDD 1 2 (by decide)).nonempty
      · intro l
        fin_cases l <;> simp
    · refine ⟨0, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩
      · exact (hDD 2 0 (by decide)).nonempty
      · exact (hDD 2 1 (by decide)).nonempty
      · intro l
        fin_cases l <;> simp
  have hball : IsCombinatorialSolidTorus (⋃ i : Fin 3, D i) := by
    obtain ⟨-, hsolid, -⟩ := isCombinatorialSolidTorus_iUnion_of_ballCycle hD
      (fun i j hij => Or.inl (hDD i j hij)) hDtriple hDdeg hDconn
    exact hsolid
  have heq : (⋃ i : Fin 3, C i) = ⋃ z ∈ (s.1 : Set E3), (graphDualCell M L z).space := by
    apply Subset.antisymm
    · exact iUnion_subset fun i => subset_iUnion₂_of_subset (v i) (hv i) subset_rfl
    · refine iUnion₂_subset fun z hz => ?_
      obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      have hiz : v i = z := congrArg Subtype.val hi
      exact subset_iUnion_of_subset i (by rw [← hiz])
  rw [← image_iUnion, heq] at hball
  exact hball

open Classical in
theorem isCombinatorialSolidTorus_compactFaceTorus_of_cycle
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    {f : E3 → E3} (hf : IsPLHomeomorphOn f (compactDualNeighborhood M K)
      (f '' compactDualNeighborhood M K)) (s : CompactSimplexIndex K 3) :
    IsCombinatorialSolidTorus (compactFaceTorus
      (compactVertexBallImage (compactDualCutCell M K hKM) f) s) := by
  rw [compactFaceTorus_compactDual_eq M K hKM f s]
  exact isCombinatorialSolidTorus_image_iUnion_graphDualCells M K hM hKM s hf

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem mem_interior_subfamily {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {D : ι → Set X} (hD : ∀ i, IsClosed (D i)) {J : Set ι} {x : X}
    (hx : x ∈ interior (⋃ i, D i)) (hforeign : ∀ i ∉ J, x ∉ D i) :
    x ∈ interior (⋃ i ∈ J, D i) := by
  classical
  let F := ⋃ i ∉ J, D i
  have hF : IsClosed F :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hD i
  have hxF : x ∉ F := by
    intro hxF
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
    obtain ⟨hiJ, hxi⟩ := mem_iUnion.mp hi
    exact hforeign i hiJ hxi
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset ((isOpen_interior.sdiff hF).mem_nhds ⟨hx, hxF⟩) ?_
  rintro y ⟨hy, hyF⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (interior_subset hy)
  by_cases hi : i ∈ J
  · exact mem_iUnion₂.mpr ⟨i, hi, hyi⟩
  · exact (hyF (mem_iUnion₂.mpr ⟨i, hi, hyi⟩)).elim

theorem image_graphSkeleton_inter_convexHull_subset_interior_graphDualCells
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces] [Finite K.faces]
    {f h : E3 → E3} (hf : ContinuousOn f (compactDualNeighborhood M K))
    (hN : f '' compactDualNeighborhood M K ∈ nhdsSet (h '' compactGraphSkeleton K))
    (havoid : ∀ v ∈ K.vertices, ∀ s ∈ K.faces, v ∉ s →
      Disjoint (f '' (graphDualCell M (restrict K (compactGraphSkeleton K)) v).space)
        (h '' convexHull ℝ (s : Set E3))) {s : Finset E3} (hs : s ∈ K.faces) :
    h '' (compactGraphSkeleton K ∩ convexHull ℝ (s : Set E3)) ⊆
      interior (f '' (⋃ v ∈ (s : Set E3),
        (graphDualCell M (restrict K (compactGraphSkeleton K)) v).space)) := by
  classical
  let L := restrict K (compactGraphSkeleton K)
  let D (v : K.vertices) := f '' (graphDualCell M L v).space
  let _ : Finite K.vertices := (SimplicialComplex.finite_vertices K).to_subtype
  have hD : ∀ v, IsClosed (D v) := by
    intro v
    let _ : Finite (graphDualCell M L v).faces := (graphDualCell_faces_finite M L v).to_subtype
    exact ((SimplicialComplex.isCompact_geometricSpace _).image_of_continuousOn
      (hf.mono (subset_iUnion₂_of_subset (v : E3) v.2 subset_rfl))).isClosed
  have hDN : (⋃ v, D v) = f '' compactDualNeighborhood M K := by
    simp only [D, ← image_iUnion, iUnion_coe_set, compactDualNeighborhood, L]
  rintro y ⟨x, hx, rfl⟩
  have hxN : h x ∈ interior (⋃ v, D v) := by
    rw [hDN]
    exact subset_interior_iff_mem_nhdsSet.mpr hN ⟨x, hx.1, rfl⟩
  have hxJ := mem_interior_subfamily hD (J := {v : K.vertices | (v : E3) ∈ s}) hxN
    (fun v hv hvD => (Set.disjoint_left.mp (havoid v v.2 s hs hv)) hvD ⟨x, hx.2, rfl⟩)
  apply interior_mono ?_ hxJ
  refine iUnion₂_subset fun v hv => image_mono ?_
  exact subset_iUnion₂_of_subset (v : E3) hv subset_rfl

theorem compactGraphRecognition
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) {f h : E3 → E3}
    (hf : ContinuousOn f (compactDualNeighborhood M K))
    (hN : f '' compactDualNeighborhood M K ∈ nhdsSet (h '' compactGraphSkeleton K))
    (havoid : ∀ v ∈ K.vertices, ∀ s ∈ K.faces, v ∉ s →
      Disjoint (f '' (graphDualCell M (restrict K (compactGraphSkeleton K)) v).space)
        (h '' convexHull ℝ (s : Set E3))) :
    (∀ w : CompactVertexIndex K K, h '' (w.1 : Set E3) ⊆
      interior (compactVertexBallImage (compactDualCutCell M K hKM) f w)) ∧
    (∀ (e : CompactEdgeIndex K K) (s : CompactSimplexIndex K 3),
      (compactSplitDiskImage (compactDualCutCell M K hKM) f e ∩
        h '' convexHull ℝ (s.1 : Set E3)).Nonempty → Incident e.1 s.1) ∧
    (∀ (w : CompactVertexIndex K K) (s : CompactSimplexIndex K 3),
      (compactVertexBallImage (compactDualCutCell M K hKM) f w ∩
        h '' convexHull ℝ (s.1 : Set E3)).Nonempty → Incident w.1 s.1) ∧
    (∀ s : CompactSimplexIndex K 3, h '' compactSimplexRim s.1 ⊆
      interior (compactFaceTorus
        (compactVertexBallImage (compactDualCutCell M K hKM) f) s)) := by
  classical
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  have hinc (w : CompactVertexIndex K K) (s : Finset E3) (hs : s ∈ K.faces)
      (hx : (f '' compactDualVertexBall M K w ∩ h '' convexHull ℝ (s : Set E3)).Nonempty) :
      Incident w.1 s := by
    by_contra hnot
    have hv : w.1.centroid ℝ id ∉ s := by
      intro hv
      apply hnot
      rw [Incident, ← singleton_centroid_eq_compactVertexIndex w,
        Finset.coe_singleton, singleton_subset_iff]
      exact subset_convexHull ℝ _ hv
    obtain ⟨x, hx⟩ := hx
    exact (Set.disjoint_left.mp (havoid _ (centroid_mem_vertices_compactVertexIndex w)
      s hs hv)) hx.1 hx.2
  refine ⟨?_, ?_, fun w s => hinc w s.1 s.2.1, ?_⟩
  · intro w
    have hw := image_graphSkeleton_inter_convexHull_subset_interior_graphDualCells
      M K hf hN havoid w.2.1
    have hsrc : (w.1 : Set E3) ⊆
        compactGraphSkeleton K ∩ convexHull ℝ (w.1 : Set E3) :=
      subset_inter ((subset_convexHull ℝ _).trans w.2.2.2) (subset_convexHull ℝ _)
    have hout := (image_mono hsrc).trans hw
    have hset : (w.1 : Set E3) = {w.1.centroid ℝ id} := by
      simpa only [Finset.coe_singleton] using
        congrArg (fun t : Finset E3 => (t : Set E3))
          (singleton_centroid_eq_compactVertexIndex w).symm
    simpa only [hset, biUnion_singleton, compactDualVertexBall, compactVertexBallImage,
      compactDualCutCell] using hout
  · intro e s hx
    obtain ⟨w, w', -, he, hD⟩ := compactDualSplitDisk_eq_inter_vertexBalls M K hKM e
    obtain ⟨x, hxD, hxs⟩ := hx
    obtain ⟨z, hz, rfl⟩ := hxD
    change z ∈ compactDualSplitDisk M K hKM e at hz
    rw [hD] at hz
    have hw := hinc w s.1 s.2.1 ⟨f z, ⟨z, hz.1, rfl⟩, hxs⟩
    have hw' := hinc w' s.1 s.2.1 ⟨f z, ⟨z, hz.2, rfl⟩, hxs⟩
    change (e.1 : Set E3) ⊆ convexHull ℝ (s.1 : Set E3)
    rw [he]
    exact union_subset hw hw'
  · intro s
    rw [compactFaceTorus_compactDual_eq M K hKM f s]
    exact (image_mono (subset_inter
      (compactSimplexRim_subset_graphSkeleton s.2.1 s.2.2.le)
      (compactSimplexRim_subset s.1))).trans
        (image_graphSkeleton_inter_convexHull_subset_interior_graphDualCells
          M K hf hN havoid s.2.1)

end DifferentialGeometry.Topology.PiecewiseLinear
