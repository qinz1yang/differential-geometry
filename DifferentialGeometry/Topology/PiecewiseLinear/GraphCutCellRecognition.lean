/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GraphArcSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCellSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphPatches
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphResidualSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFinitePieceRestriction
public import DifferentialGeometry.Topology.PiecewiseLinear.RefinedResidualBalls

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.boundary_eq_empty
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B : Set M} (h : IsPLCellOn 0 S B) : B = ∅ := by
  obtain ⟨P, r, u, -, -, -, hB⟩ := h
  simpa only [stdSimplexBoundary_zero, image_empty] using hB

theorem LocallyFinitePLPieceIn.isPLCellOn_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set M} (T : LocallyFinitePLPieceIn E 3 M U) {x : E} (hx : x ∈ T.complex.space) :
    IsPLCellOn 0 {T.map x} ∅ := by
  have hball : IsPLBall 0 ({x} : Set E) :=
    ⟨fun _ => x, isPLHomeomorphOn_const_stdSimplex_fin_one x⟩
  obtain ⟨B, hB⟩ := T.exists_isPLCellOn_image (singleton_subset_iff.mpr hx) (by omega) hball
  rw [image_singleton] at hB
  exact hB.boundary_eq_empty ▸ hB

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

theorem exists_graphCutFamily_cell_boundaries
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) :
    ∃ B : CutLabelOf 𝒦 𝒦' → Set M,
      ∀ l, IsPLCellOn (dim l) (graphCutFamily 𝒦 𝒦' l) (B l) := by
  classical
  have hall : ∀ l : CutLabelOf 𝒦 𝒦',
      ∃ B, IsPLCellOn (dim l) (graphCutFamily 𝒦 𝒦' l) B := by
    intro l
    cases l with
    | vertexBall w =>
        exact ⟨_, isPLCellOn_graphVertexCell hsub hmap
          hK'.isCombinatorialManifoldWithBoundary w⟩
    | tetraBall t => exact exists_isPLCellOn_graphResidualTetrahedron hsub hmap t
    | splitDisk e => exact ⟨_, isPLCellOn_graphSplitCell hK' e⟩
    | faceDisk s => exact exists_isPLCellOn_graphResidualTriangle hsub hmap s
    | patch p =>
        simpa only [dim, graphCutFamily, inter_comm] using
          exists_isPLCellOn_graphVertexCell_inter_residualTetrahedron
            hsub hmap p.1.1 p.1.2 p.2
    | faceArc a =>
        exact exists_isPLCellOn_graphVertexCell_inter_residualTriangle
          hsub hmap a.1.1 a.1.2 a.2
    | edgeArc i =>
        simpa only [dim, graphCutFamily, inter_comm] using
          exists_isPLCellOn_graphSplitCell_inter_residualTetrahedron
            hsub hmap i.1.1 i.1.2 i.2
    | markedPoint p =>
        obtain ⟨x, hx⟩ := exists_singleton_graphSplitCell_inter_residualTriangle
          hsub hmap p.1.1 p.1.2 p.2
        have hxp : x ∈ graphSplitCell 𝒦 𝒦' p.1.2 ∩
            graphResidualCell 𝒦 𝒦' p.1.1.1 := hx.symm ▸ mem_singleton x
        obtain ⟨y, hy, hxy⟩ := hxp.1
        refine ⟨∅, ?_⟩
        change IsPLCellOn 0 (graphSplitCell 𝒦 𝒦' p.1.2 ∩
          graphResidualCell 𝒦 𝒦' p.1.1.1) ∅
        rw [hx, ← hxy]
        exact 𝒦'.isPLCellOn_singleton (splittingDisk_space_subset _ p.1.2.2.1 hy)
  choose B hB using hall
  exact ⟨B, hB⟩

theorem graphCutFamily_subset_eq_or_dim_lt
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (l m : CutLabelOf 𝒦 𝒦')
    (h : graphCutFamily 𝒦 𝒦' m ⊆ graphCutFamily 𝒦 𝒦' l) :
    m = l ∨ dim m < dim l := by
  obtain ⟨hV, hE, hF, hP⟩ :=
    graphCutFamily_subset_strict_on_recognized_sources hU hsub hmap hK'
  obtain ⟨hA, hI⟩ := graphCutFamily_subset_strict_on_arcs hsub hmap
  cases m with
  | vertexBall w => exact hV w l h
  | tetraBall t =>
      exact Or.inl (graphCutFamily_subset_strict_on_tetrahedra hsub hmap t l h)
  | splitDisk e => exact hE e l h
  | faceDisk s => exact hF s l h
  | patch p => exact graphCutFamily_subset_strict_on_patches hsub hmap p l h
  | faceArc a => exact hA a l h
  | edgeArc i => exact hI i l h
  | markedPoint p => exact hP p l h

theorem isPLCellOn_graphMarkedPoint_proper_faces
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (p : MarkIndex 𝒦 𝒦') :
    IsPLCellOn 0 (graphCutFamily 𝒦 𝒦' (.markedPoint p))
      (⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.markedPoint p) \ {.markedPoint p},
        graphCutFamily 𝒦 𝒦' m) := by
  obtain ⟨B, hB⟩ := exists_graphCutFamily_cell_boundaries hsub hmap hK'
  have hem : (⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦')
      (.markedPoint p) \ {.markedPoint p}, graphCutFamily 𝒦 𝒦' m) = ∅ := by
    apply iUnion_eq_empty.mpr
    intro m
    apply iUnion_eq_empty.mpr
    intro hm
    have hd := (hB m).dim_le_of_subset (hB (.markedPoint p)) hm.1
    have hm0 : ∃ q, m = .markedPoint q := by
      cases m <;> simp_all [dim]
    obtain ⟨q, rfl⟩ := hm0
    exact (hm.2 (congrArg Label.markedPoint
      ((graphMarkedPoint_subset_iff hsub hmap q p).mp hm.1))).elim
  rw [hem]
  exact (hB (.markedPoint p)).boundary_eq_empty ▸ hB (.markedPoint p)

end DifferentialGeometry.Topology.PiecewiseLinear
