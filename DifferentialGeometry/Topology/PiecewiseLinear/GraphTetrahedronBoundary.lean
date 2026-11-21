/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCellBoundaries
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCellSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphResidualSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.RefinedResidualBalls
public import Mathlib.Topology.LocallyFinite

@[expose] public section

section

open Set Topology

theorem frontier_subset_iUnion_of_locallyFinite_closed_cover
    {ι X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    (F : ι → Set X) (hF : ∀ i, IsClosed (F i)) (hcover : (⋃ i, F i) = U)
    (hlocal : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {i | (F i ∩ V).Nonempty}.Finite) (i : ι) :
    frontier (F i) ⊆ ⋃ j ∈ {j | j ≠ i}, F j := by
  classical
  intro x hx
  have hxU : x ∈ U := hcover ▸ mem_iUnion_of_mem i ((hF i).frontier_subset hx)
  by_contra hnot
  have hxnot : ∀ j, j ≠ i → x ∉ F j := fun j hji hxj =>
    hnot (mem_iUnion₂.mpr ⟨j, hji, hxj⟩)
  obtain ⟨V, hV, hfin⟩ := hlocal x hxU
  let A := {j | (F j ∩ V).Nonempty} \ {i}
  have hAc : (⋂ j ∈ A, (F j)ᶜ) ∈ 𝓝 x := (Filter.biInter_mem hfin.sdiff).mpr
    fun j hj => (hF j).isOpen_compl.mem_nhds (hxnot j hj.2)
  have hN : (U ∩ V) ∩ (⋂ j ∈ A, (F j)ᶜ) ∈ 𝓝 x :=
    Filter.inter_mem (Filter.inter_mem (hU.mem_nhds hxU) hV) hAc
  have hsub : (U ∩ V) ∩ (⋂ j ∈ A, (F j)ᶜ) ⊆ F i := by
    rintro y ⟨⟨hyU, hyV⟩, hyA⟩
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hcover.symm ▸ hyU)
    by_cases hji : j = i
    · exact hji ▸ hyj
    · exact (mem_iInter₂.mp hyA j ⟨⟨y, hyj, hyV⟩, hji⟩ hyj).elim
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hN hsub))
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  [FiniteDimensional ℝ Ea] {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

omit [FiniteDimensional ℝ Ea] [T2Space M] in
theorem graphResidualCell_subset_compl_interior_vertex_union (t : Finset Ea) :
    graphResidualCell 𝒦 𝒦' t ⊆
      (interior (⋃ w : VertexIndex 𝒦 𝒦', graphVertexCell 𝒦 𝒦' w))ᶜ :=
  closure_minimal (fun _ hx => fun hi => hx.2 (interior_subset hi))
    isOpen_interior.isClosed_compl

theorem graphResidualCell_inter_vertex_subset_boundary
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK' : IsCombinatorialManifoldWithBoundary 3 𝒦'.complex)
    (t : Finset Ea) (w : VertexIndex 𝒦 𝒦') :
    graphResidualCell 𝒦 𝒦' t ∩ graphVertexCell 𝒦 𝒦' w ⊆
      graphVertexBoundary 𝒦 𝒦' w := by
  have hcell := isPLCellOn_graphVertexCell hsub hmap hK' w
  rw [hcell.boundary_eq_frontier, hcell.isCompact.isClosed.frontier_eq]
  intro x hx
  exact ⟨hx.2, fun hi => graphResidualCell_subset_compl_interior_vertex_union t
    hx.1 (interior_mono (subset_iUnion (graphVertexCell 𝒦 𝒦') w) hi)⟩

theorem graphVertexBoundary_eq_iUnion_splits_union_patches
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (hmap : 𝒦'.map = 𝒦.map) (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (w : VertexIndex 𝒦 𝒦') :
    graphVertexBoundary 𝒦 𝒦' w =
      (⋃ e : EdgeIndex 𝒦 𝒦', ⋃ (_ : w.1 ⊆ e.1),
        graphSplitCell 𝒦 𝒦' e) ∪
      ⋃ t : SimplexIndex 𝒦 4, ⋃ (_ : Incident w.1 t.1),
        graphResidualCell 𝒦 𝒦' t.1 ∩ graphVertexCell 𝒦 𝒦' w := by
  classical
  let C := graphVertexCell 𝒦 𝒦'
  let R : SimplexIndex 𝒦 4 → Set M := fun t => graphResidualCell 𝒦 𝒦' t.1
  let F : VertexIndex 𝒦 𝒦' ⊕ SimplexIndex 𝒦 4 → Set M := Sum.elim C R
  have hC := isPLCellOn_graphVertexCell hsub hmap
    hK'.isCombinatorialManifoldWithBoundary
  have hF : ∀ i, IsClosed (F i) := by
    rintro (v | t)
    · exact (hC v).isCompact.isClosed
    · exact isClosed_closure
  have hcover : (⋃ i, F i) = U := by
    rw [iUnion_sum]
    exact (eq_iUnion_graphVertexCell_union_residuals 𝒦 𝒦' hK).symm
  have hlocal : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {i | (F i ∩ V).Nonempty}.Finite := by
    intro x hx
    obtain ⟨V, hV, hfV⟩ := locallyFinite_graphVertexCell 𝒦 𝒦' x hx
    obtain ⟨W, hW, hfW⟩ := locallyFinite_graphResidualCell 𝒦 𝒦' 4 x hx
    refine ⟨V ∩ W, Filter.inter_mem hV hW, ?_⟩
    apply ((hfV.image Sum.inl).union (hfW.image Sum.inr)).subset
    rintro (v | t) ⟨y, hy, hyV, hyW⟩
    · exact Or.inl ⟨v, ⟨y, hy, hyV⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨y, hy, hyW⟩, rfl⟩
  apply Subset.antisymm
  · intro x hx
    have hxf : x ∈ frontier (F (.inl w)) := (hC w).boundary_eq_frontier ▸ hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp
      (frontier_subset_iUnion_of_locallyFinite_closed_cover hU F hF hcover hlocal (.inl w) hxf)
    have hxC : x ∈ C w := (hC w).boundary_subset hx
    rcases i with v | t
    · have hwv : w ≠ v := fun heq => hi (congrArg Sum.inl heq.symm)
      obtain ⟨e, -, heq⟩ := exists_graphSplitCell_of_vertex_inter_nonempty
        hsub hmap w v hwv ⟨x, hxC, hxi⟩
      have hxe : x ∈ graphSplitCell 𝒦 𝒦' e := heq.symm ▸ ⟨hxC, hxi⟩
      have hwe := vertex_subset_edge_of_graphVertexCell_inter_splitCell_nonempty
        hsub hmap w e ⟨x, hxC, hxe⟩
      exact Or.inl (mem_iUnion₂.mpr ⟨e, hwe, hxe⟩)
    · have hwt := (graphVertexCell_inter_simplexBody_nonempty_iff
        hsub hmap w t.2.1).mp ⟨x, hxC, graphResidualCell_subset_simplexBody t.2.1 hxi⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨t, hwt, hxi, hxC⟩)
  · refine union_subset (iUnion₂_subset fun e hwe => ?_)
      (iUnion₂_subset fun t _ => ?_)
    · exact graphSplitCell_subset_vertex_boundary hsub hmap hK' w e hwe
    · exact graphResidualCell_inter_vertex_subset_boundary
        hsub hmap hK'.isCombinatorialManifoldWithBoundary t.1 w

theorem graphVertexBoundary_eq_iUnion_proper_faces
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (hmap : 𝒦'.map = 𝒦.map) (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (w : VertexIndex 𝒦 𝒦') :
    graphVertexBoundary 𝒦 𝒦' w =
      ⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.vertexBall w) \ {.vertexBall w},
        graphCutFamily 𝒦 𝒦' m := by
  classical
  have hC := isPLCellOn_graphVertexCell hsub hmap
    hK'.isCombinatorialManifoldWithBoundary w
  apply Subset.antisymm
  · intro x hx
    rw [graphVertexBoundary_eq_iUnion_splits_union_patches hU hsub hmap hK hK'] at hx
    rcases hx with hx | hx
    · obtain ⟨e, hwe, hxe⟩ := mem_iUnion₂.mp hx
      have he := (graphSplitCell_subset_vertex_boundary hsub hmap hK' w e hwe).trans
        hC.boundary_subset
      exact mem_iUnion₂.mpr ⟨.splitDisk e, ⟨he, by simp⟩, hxe⟩
    · obtain ⟨t, hwt, hxt⟩ := mem_iUnion₂.mp hx
      let p : PatchIndex 𝒦 𝒦' := ⟨(t, w), hwt⟩
      exact mem_iUnion₂.mpr ⟨.patch p, ⟨inter_subset_right, by simp⟩, hxt⟩
  · refine iUnion₂_subset fun l hl => ?_
    have hsubC : graphCutFamily 𝒦 𝒦' l ⊆ graphVertexCell 𝒦 𝒦' w := hl.1
    have hne : l ≠ .vertexBall w := hl.2
    have hR : ∀ t x, x ∈ graphResidualCell 𝒦 𝒦' t →
        x ∈ graphVertexCell 𝒦 𝒦' w → x ∈ graphVertexBoundary 𝒦 𝒦' w :=
      fun t x hxR hxC => graphResidualCell_inter_vertex_subset_boundary
        hsub hmap hK'.isCombinatorialManifoldWithBoundary t w ⟨hxR, hxC⟩
    cases l with
    | vertexBall z =>
        exact (hne (congrArg Label.vertexBall
          ((graphVertexCell_subset_iff z w).mp hsubC))).elim
    | splitDisk e =>
        obtain ⟨x, hx⟩ := (isPLCellOn_graphSplitCell hK' e).nonempty
        have hwe := vertex_subset_edge_of_graphVertexCell_inter_splitCell_nonempty
          hsub hmap w e ⟨x, hsubC hx, hx⟩
        exact graphSplitCell_subset_vertex_boundary hsub hmap hK' w e hwe
    | tetraBall t => exact fun x hx => hR t.1 x hx (hsubC hx)
    | faceDisk s => exact fun x hx => hR s.1 x hx (hsubC hx)
    | patch p => exact fun x hx => hR p.1.1.1 x hx.1 (hsubC hx)
    | faceArc a => exact fun x hx => hR a.1.1.1 x hx.2 (hsubC hx)
    | edgeArc i => exact fun x hx => hR i.1.1.1 x hx.1 (hsubC hx)
    | markedPoint p => exact fun x hx => hR p.1.1.1 x hx.2 (hsubC hx)

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  [FiniteDimensional ℝ Ea] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

omit [T2Space M] in
theorem graphResidualCell_inter_vertex_subset_frontier
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK' : IsCombinatorialManifoldWithBoundary 3 𝒦'.complex)
    (t : Finset Ea) (w : VertexIndex 𝒦 𝒦') :
    graphResidualCell 𝒦 𝒦' t ∩ graphVertexCell 𝒦 𝒦' w ⊆
      frontier (graphResidualCell 𝒦 𝒦' t) := by
  have hC := isPLCellOn_graphVertexCell hsub hmap hK' w
  have hc : IsClosed (graphResidualCell 𝒦 𝒦' t) := isClosed_closure
  rw [hc.frontier_eq]
  rintro x ⟨hxR, hxC⟩
  refine ⟨hxR, fun hxi => ?_⟩
  obtain ⟨y, hyR, hyC⟩ := mem_closure_iff.mp (hC.subset_closure_interior hxC)
    _ isOpen_interior hxi
  exact graphResidualCell_subset_compl_interior_vertex_union t
    (interior_subset hyR) (interior_mono (subset_iUnion (graphVertexCell 𝒦 𝒦') w) hyC)

theorem triangleBody_subset_frontier_tetrahedronBody
    (s : SimplexIndex 𝒦 3) (t : SimplexIndex 𝒦 4) (hst : s.1 ⊆ t.1) :
    simplexBody 𝒦 s.1 ⊆ frontier (simplexBody 𝒦 t.1) := by
  classical
  let S := simplexComplex t.1 (𝒦.complex.indep t.2.1)
  have hS : S.space = convexHull ℝ (t.1 : Set Ea) :=
    simplexComplex_space _ _ (𝒦.complex.nonempty_of_mem_faces t.2.1)
  have hball : IsPLBall 3 S.space := hS.symm ▸
    isPLBall_convexHull_of_affineIndependent t.1 (𝒦.complex.indep t.2.1) t.2.2
  have hcell := 𝒦.isPLCellOn_image_boundaryComplex S (simplexComplex_faces_finite _ _)
    (hS.symm ▸ 𝒦.complex.convexHull_subset_space t.2.1) (by omega) hball
  have hface : s.1 ∈ (simplexBoundary t.1 (𝒦.complex.indep t.2.1)).faces := by
    refine ⟨hst, 𝒦.complex.nonempty_of_mem_faces s.2.1, ?_⟩
    intro heq
    have := congrArg Finset.card heq
    rw [s.2.2, t.2.2] at this
    omega
  rw [hS] at hcell
  change 𝒦.map '' convexHull ℝ (s.1 : Set Ea) ⊆
    frontier (𝒦.map '' convexHull ℝ (t.1 : Set Ea))
  rw [← hcell.boundary_eq_frontier]
  change 𝒦.map '' convexHull ℝ (s.1 : Set Ea) ⊆
    𝒦.map '' (boundaryComplex 3 (simplexComplex t.1 (𝒦.complex.indep t.2.1))).space
  rw [boundaryComplex_simplexComplex
    (𝒦.complex.indep t.2.1) t.2.2]
  exact image_mono ((simplexBoundary t.1 (𝒦.complex.indep t.2.1)).convexHull_subset_space hface)

theorem graphResidualTriangle_subset_frontier_tetrahedron
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (s : SimplexIndex 𝒦 3) (t : SimplexIndex 𝒦 4) (hst : s.1 ⊆ t.1) :
    graphResidualCell 𝒦 𝒦' s.1 ⊆ frontier (graphResidualCell 𝒦 𝒦' t.1) := by
  have hRt : graphResidualCell 𝒦 𝒦' s.1 ⊆ graphResidualCell 𝒦 𝒦' t.1 :=
    (graphResidualCell_subset_iff hsub hmap s.2.1 t.2.1 (by omega)).mpr hst
  have hc : IsClosed (graphResidualCell 𝒦 𝒦' t.1) := isClosed_closure
  rw [hc.frontier_eq]
  intro x hx
  refine ⟨hRt hx, fun hxi => ?_⟩
  have hxf := triangleBody_subset_frontier_tetrahedronBody s t hst
    (graphResidualCell_subset_simplexBody s.2.1 hx)
  exact hxf.2 (interior_mono (graphResidualCell_subset_simplexBody t.2.1) hxi)

theorem graphResidualTetrahedron_frontier_eq_iUnion_proper_faces
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (hmap : 𝒦'.map = 𝒦.map) (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (t : SimplexIndex 𝒦 4) :
    frontier (graphResidualCell 𝒦 𝒦' t.1) =
      ⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.tetraBall t) \ {.tetraBall t},
        graphCutFamily 𝒦 𝒦' m := by
  classical
  let C := graphVertexCell 𝒦 𝒦'
  let R : SimplexIndex 𝒦 4 → Set M := fun u => graphResidualCell 𝒦 𝒦' u.1
  let F : VertexIndex 𝒦 𝒦' ⊕ SimplexIndex 𝒦 4 → Set M := Sum.elim C R
  have hC := isPLCellOn_graphVertexCell hsub hmap
    hK'.isCombinatorialManifoldWithBoundary
  have hF : ∀ i, IsClosed (F i) := by
    rintro (v | u)
    · exact (hC v).isCompact.isClosed
    · exact isClosed_closure
  have hcover : (⋃ i, F i) = U := by
    rw [iUnion_sum]
    exact (eq_iUnion_graphVertexCell_union_residuals 𝒦 𝒦' hK).symm
  have hlocal : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {i | (F i ∩ V).Nonempty}.Finite := by
    intro x hx
    obtain ⟨V, hV, hfV⟩ := locallyFinite_graphVertexCell 𝒦 𝒦' x hx
    obtain ⟨W, hW, hfW⟩ := locallyFinite_graphResidualCell 𝒦 𝒦' 4 x hx
    refine ⟨V ∩ W, Filter.inter_mem hV hW, ?_⟩
    apply ((hfV.image Sum.inl).union (hfW.image Sum.inr)).subset
    rintro (v | u) ⟨y, hy, hyV, hyW⟩
    · exact Or.inl ⟨v, ⟨y, hy, hyV⟩, rfl⟩
    · exact Or.inr ⟨u, ⟨y, hy, hyW⟩, rfl⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp
      (frontier_subset_iUnion_of_locallyFinite_closed_cover hU F hF hcover hlocal (.inr t) hx)
    have hxR : x ∈ R t := isClosed_closure.frontier_subset hx
    rcases i with w | u
    · have hwt := (graphVertexCell_inter_simplexBody_nonempty_iff
        hsub hmap w t.2.1).mp
          ⟨x, hxi, graphResidualCell_subset_simplexBody t.2.1 hxR⟩
      let p : PatchIndex 𝒦 𝒦' := ⟨(t, w), hwt⟩
      exact mem_iUnion₂.mpr ⟨.patch p, ⟨inter_subset_left, by simp⟩, hxR, hxi⟩
    · have hut : u ≠ t := fun heq => hi (congrArg Sum.inr heq)
      have hxI : x ∈ graphResidualCell 𝒦 𝒦' (u.1 ∩ t.1) :=
        (graphResidualCell_inter hsub hmap u.2.1 t.2.1).subset ⟨hxi, hxR⟩
      have hne : (u.1 ∩ t.1).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty.mp he] at hxI
        simp [graphResidualCell, simplexBody] at hxI
      have hface := 𝒦.complex.down_closed u.2.1 Finset.inter_subset_left hne
      have hcard : (u.1 ∩ t.1).card = 3 := by
        have hlt : (u.1 ∩ t.1).card < 4 := by
          have hn : u.1 ∩ t.1 ≠ u.1 := by
            intro he
            have hut' : u.1 ⊆ t.1 := he ▸ Finset.inter_subset_right
            exact hut (Subtype.ext (Finset.eq_of_subset_of_card_le hut' (by rw [u.2.2, t.2.2])))
          have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, hn⟩)
          omega
        by_contra h3
        have hem := graphResidualCell_eq_empty_of_card_le_two hsub hmap hface
          (by omega)
        rw [hem] at hxI
        exact hxI
      let s : SimplexIndex 𝒦 3 := ⟨u.1 ∩ t.1, hface, hcard⟩
      have hsR := (graphResidualCell_subset_iff hsub hmap s.2.1 t.2.1
        (by omega)).mpr Finset.inter_subset_right
      exact mem_iUnion₂.mpr ⟨.faceDisk s, ⟨hsR, by simp⟩, hxI⟩
  · refine iUnion₂_subset fun l hl => ?_
    have hsubR : graphCutFamily 𝒦 𝒦' l ⊆ graphResidualCell 𝒦 𝒦' t.1 := hl.1
    have hV : ∀ w x, x ∈ graphVertexCell 𝒦 𝒦' w →
        x ∈ graphResidualCell 𝒦 𝒦' t.1 →
        x ∈ frontier (graphResidualCell 𝒦 𝒦' t.1) := fun w x hxC hxR =>
      graphResidualCell_inter_vertex_subset_frontier hsub hmap
        hK'.isCombinatorialManifoldWithBoundary t.1 w ⟨hxR, hxC⟩
    have hE : ∀ e x, x ∈ graphSplitCell 𝒦 𝒦' e →
        x ∈ graphResidualCell 𝒦 𝒦' t.1 →
        x ∈ frontier (graphResidualCell 𝒦 𝒦' t.1) := by
      intro e x hxe hxR
      obtain ⟨w, z, -, -, heq⟩ := exists_graphSplitCell_endpoints hsub hmap e
      exact hV w x (heq.subset hxe).1 hxR
    cases l with
    | vertexBall w => exact fun x hx => hV w x hx (hsubR hx)
    | tetraBall u =>
        exact (hl.2 (congrArg Label.tetraBall
          ((graphResidualTetrahedron_subset_iff hsub hmap u t).mp hsubR))).elim
    | splitDisk e => exact fun x hx => hE e x hx (hsubR hx)
    | faceDisk s =>
        exact graphResidualTriangle_subset_frontier_tetrahedron hsub hmap s t
          ((graphResidualCell_subset_iff hsub hmap s.2.1 t.2.1 (by omega)).mp hsubR)
    | patch p => exact fun x hx => hV p.1.2 x hx.2 (hsubR hx)
    | faceArc a => exact fun x hx => hV a.1.2 x hx.1 (hsubR hx)
    | edgeArc i => exact fun x hx => hE i.1.2 x hx.2 (hsubR hx)
    | markedPoint p => exact fun x hx => hE p.1.2 x hx.1 (hsubR hx)

theorem isPLCellOn_graphResidualTetrahedron_proper_faces
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (hmap : 𝒦'.map = 𝒦.map) (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (t : SimplexIndex 𝒦 4) :
    IsPLCellOn 3 (graphResidualCell 𝒦 𝒦' t.1)
      (⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.tetraBall t) \ {.tetraBall t},
        graphCutFamily 𝒦 𝒦' m) := by
  obtain ⟨B, hB⟩ := exists_isPLCellOn_graphResidualTetrahedron hsub hmap t
  rwa [hB.boundary_eq_frontier,
    graphResidualTetrahedron_frontier_eq_iUnion_proper_faces hU hsub hmap hK hK'] at hB

end DifferentialGeometry.Topology.PiecewiseLinear
