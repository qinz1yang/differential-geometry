/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualCells
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplementLink
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexGeometry
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactResidualRecognition
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexSpace

@[expose] public section

section CompactDualBoundary

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualCutBoundary_vertexBall (M K : Geometry.SimplicialComplex ℝ E3)
    (hKM : K.faces ⊆ M.faces) (w : CompactVertexIndex K K) :
    compactDualCutBoundary M K hKM (.vertexBall w) =
      (boundaryComplex 3 (graphDualCell M (restrict K (compactGraphSkeleton K))
        (w.1.centroid ℝ id))).space := by
  classical
  change (boundaryComplex 3 (restrict (secondDerived M)
    (graphDualCell M (restrict K (compactGraphSkeleton K))
      (w.1.centroid ℝ id)).space)).space = _
  let L := restrict K (compactGraphSkeleton K)
  let G := graphDualCell M L (w.1.centroid ℝ id)
  have hGRc : G.faces ⊆ (@secondDerived E3 _ _ (Classical.decEq E3) M).faces :=
    (graphDualCell_faces_subset M L (w.1.centroid ℝ id)).trans
      (@derivedNeighborhood_faces_subset E3 _ _ (Classical.decEq E3) M L)
  have hR : @secondDerived E3 _ _ (Classical.decEq E3) M = secondDerived M :=
    congrArg (fun d : DecidableEq E3 => @secondDerived E3 _ _ d M)
      (Subsingleton.elim _ _)
  have hGR : G.faces ⊆ (secondDerived M).faces := hR ▸ hGRc
  have hEq : restrict (secondDerived M) G.space = G :=
    restrict_eq_of_subcomplex (secondDerived M) G hGR
  exact congrArg (fun A : Geometry.SimplicialComplex ℝ E3 => (boundaryComplex 3 A).space) hEq

open Classical in
theorem compactDualCutBoundary_splitDisk (M K : Geometry.SimplicialComplex ℝ E3)
    (hKM : K.faces ⊆ M.faces) (e : CompactEdgeIndex K K) :
    compactDualCutBoundary M K hKM (.splitDisk e) =
      (boundaryComplex 2 (splittingDisk M e.1 (hKM e.2.1))).space := by
  classical
  change (boundaryComplex 2 (restrict (secondDerived M)
    (splittingDisk M e.1 (hKM e.2.1)).space)).space = _
  let G := splittingDisk M e.1 (hKM e.2.1)
  have hGRc : G.faces ⊆ (@secondDerived E3 _ _ (Classical.decEq E3) M).faces :=
    splittingDisk_faces_subset M (hKM e.2.1)
  have hR : @secondDerived E3 _ _ (Classical.decEq E3) M = secondDerived M :=
    congrArg (fun d : DecidableEq E3 => @secondDerived E3 _ _ d M)
      (Subsingleton.elim _ _)
  have hGR : G.faces ⊆ (secondDerived M).faces := hR ▸ hGRc
  have hEq : restrict (secondDerived M) G.space = G :=
    restrict_eq_of_subcomplex (secondDerived M) G hGR
  exact congrArg (fun A : Geometry.SimplicialComplex ℝ E3 => (boundaryComplex 2 A).space) hEq

theorem isPLCellOn_compactDualVertexBall (M K : Geometry.SimplicialComplex ℝ E3)
    [Finite M.faces] (hKM : K.faces ⊆ M.faces)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (w : CompactVertexIndex K K) :
    IsPLCellOn 3 (compactDualVertexBall M K w)
      (compactDualCutBoundary M K hKM (.vertexBall w)) := by
  classical
  let L := restrict K (compactGraphSkeleton K)
  let G := graphDualCell M L (w.1.centroid ℝ id)
  let _ : Finite G.faces := (graphDualCell_faces_finite M L _).to_subtype
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hwL : {w.1.centroid ℝ id} ∈ L.faces := by
    rw [singleton_centroid_eq_compactVertexIndex w]
    exact ⟨w.2.1, w.2.2.2⟩
  have hball : IsPLBall 3 G.space := hM.isPLBall_graphDualCell M L hLM
    (fun _ hs => card_le_two_of_mem_restrict_compactGraphSkeleton hs) hwL
  obtain ⟨r, hr⟩ := hball
  have hcell := isPLCellOn_id_of_isPLBall hr
  rw [hr.image_stdSimplexBoundary_eq_boundaryComplex G rfl] at hcell
  rw [compactDualCutBoundary_vertexBall M K hKM w]
  exact hcell

theorem isPLCellOn_compactDualSplitDisk (M K : Geometry.SimplicialComplex ℝ E3)
    [Finite M.faces] (hKM : K.faces ⊆ M.faces)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (e : CompactEdgeIndex K K) :
    IsPLCellOn 2 (compactDualSplitDisk M K hKM e)
      (compactDualCutBoundary M K hKM (.splitDisk e)) := by
  classical
  let G := splittingDisk M e.1 (hKM e.2.1)
  let _ : Finite G.faces := (splittingDisk_faces_finite M (hKM e.2.1)).to_subtype
  have hball : IsPLBall 2 G.space :=
    hM.isPLBall_splittingDisk M (hKM e.2.1) (k := 1) e.2.2.1 (by decide)
  obtain ⟨r, hr⟩ := hball
  have hcell := isPLCellOn_id_of_isPLBall hr
  rw [hr.image_stdSimplexBoundary_eq_boundaryComplex G rfl] at hcell
  rw [compactDualCutBoundary_splitDisk M K hKM e]
  exact hcell

theorem compactDualCutBoundary_vertexBall_eq_frontier
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (w : CompactVertexIndex K K) :
    compactDualCutBoundary M K hKM (.vertexBall w) =
      frontier (compactDualVertexBall M K w) :=
  (isPLCellOn_compactDualVertexBall M K hKM hM w).boundary_eq_frontier

theorem compactDualCutCell_outerFace (M K : Geometry.SimplicialComplex ℝ E3)
    [Finite M.faces] (hKM : K.faces ⊆ M.faces)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (o : CompactOuterVertexIndex K K) :
    compactDualCutCell M K hKM (.outerFace o) =
      closure (compactDualCutBoundary M K hKM (.vertexBall o.1) \
        (K.space ∪ ⋃ e : CompactEdgeIndex K K,
          compactDualCutCell M K hKM (.splitDisk e))) := by
  rw [compactDualCutBoundary_vertexBall_eq_frontier M K hKM hM o.1]
  rfl

theorem compactDualCutCell_outerArc (M K : Geometry.SimplicialComplex ℝ E3)
    (hKM : K.faces ⊆ M.faces) (q : CompactOuterEdgeIndex K K) :
    compactDualCutCell M K hKM (.outerArc q) =
      closure (compactDualCutBoundary M K hKM (.splitDisk q.1) \ K.space) := by
  rw [compactDualCutBoundary_splitDisk M K hKM q.1]
  rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end CompactDualBoundary

section CompactDualSubcomplex

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem restrict_subcomplex_space (R A : Geometry.SimplicialComplex ℝ E3)
    (hAR : A.faces ⊆ R.faces) : (restrict R A.space).space = A.space :=
  isSubcomplexSpace_of_faces_subset R A hAR

private theorem restrict_inter_space_of_restrict_space
    {R : Geometry.SimplicialComplex ℝ E3} {P Q : Set E3}
    (hP : (restrict R P).space = P) (hQ : (restrict R Q).space = Q) :
    (restrict R (P ∩ Q)).space = P ∩ Q := by
  change IsSubcomplexSpace R (P ∩ Q)
  exact isSubcomplexSpace_inter hP hQ

private theorem restrict_iUnion_space_of_restrict_space
    {R : Geometry.SimplicialComplex ℝ E3} {I : Type*} {P : I → Set E3}
    (hP : ∀ i, (restrict R (P i)).space = P i) :
    (restrict R (⋃ i, P i)).space = ⋃ i, P i := by
  change IsSubcomplexSpace R (⋃ i, P i)
  exact isSubcomplexSpace_iUnion hP

private theorem restrict_closure_sdiff_of_restrict_spaces
    {R : Geometry.SimplicialComplex ℝ E3} [Finite R.faces] {P Q : Set E3}
    (hP : (restrict R P).space = P) (hQ : (restrict R Q).space = Q) :
    (restrict R (closure (P \ Q))).space = closure (P \ Q) := by
  change IsSubcomplexSpace R (closure (P \ Q))
  exact isSubcomplexSpace_closure_sdiff hP hQ

private theorem restrict_frontier_of_restrict_space
    {R : Geometry.SimplicialComplex ℝ E3} [Finite R.faces] {P : Set E3}
    (hP : (restrict R P).space = P) :
    (restrict R (frontier P)).space = frontier P := by
  change IsSubcomplexSpace R (frontier P)
  exact isSubcomplexSpace_frontier hP

theorem restrict_compactDualCutCell_space
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (l : CompactLabelOf K K) :
    (restrict (secondDerived M) (compactDualCutCell M K hKM l)).space =
      compactDualCutCell M K hKM l := by
  classical
  have hR : @secondDerived E3 _ _ (Classical.decEq E3) M = secondDerived M :=
    congrArg (fun d : DecidableEq E3 => @secondDerived E3 _ _ d M)
      (Subsingleton.elim _ _)
  have hV (w : CompactVertexIndex K K) :
      (restrict (secondDerived M) (compactDualVertexBall M K w)).space =
        compactDualVertexBall M K w :=
    restrict_subcomplex_space (secondDerived M) _
      (hR ▸ (graphDualCell_faces_subset M _ _).trans
        (@derivedNeighborhood_faces_subset E3 _ _ (Classical.decEq E3) M _))
  have hE (e : CompactEdgeIndex K K) :
      (restrict (secondDerived M) (compactDualSplitDisk M K hKM e)).space =
        compactDualSplitDisk M K hKM e :=
    restrict_subcomplex_space (secondDerived M) _
      (hR ▸ splittingDisk_faces_subset M (hKM e.2.1))
  have hKspace : (restrict (secondDerived M) K.space).space = K.space := by
    rw [← (secondDerived_isSubdivision K).space_eq]
    exact restrict_subcomplex_space (secondDerived M) (secondDerived K)
      (secondDerived_faces_subset hKM)
  cases l with
  | vertexBall w => exact hV w
  | splitDisk e => exact hE e
  | tetraBall t => exact restrict_compactDualResidualCell_space M K hKM t.2.1
  | faceDisk s => exact restrict_compactDualResidualCell_space M K hKM s.2.1
  | patch x =>
    exact restrict_inter_space_of_restrict_space
      (restrict_compactDualResidualCell_space M K hKM x.1.1.2.1) (hV x.1.2)
  | faceArc a =>
    exact restrict_inter_space_of_restrict_space (hV a.1.2)
      (restrict_compactDualResidualCell_space M K hKM a.1.1.2.1)
  | edgeArc i =>
    exact restrict_inter_space_of_restrict_space
      (restrict_compactDualResidualCell_space M K hKM i.1.1.2.1) (hE i.1.2)
  | markedPoint p =>
    exact restrict_inter_space_of_restrict_space (hE p.1.2)
      (restrict_compactDualResidualCell_space M K hKM p.1.1.2.1)
  | outerFace o =>
    exact restrict_closure_sdiff_of_restrict_spaces
      (restrict_frontier_of_restrict_space (hV o.1))
      (restrict_union_space hKspace (restrict_iUnion_space_of_restrict_space hE))
  | outerArc q =>
    have hbd : (restrict (secondDerived M)
        (boundaryComplex 2 (splittingDisk M q.1.1 (hKM q.1.2.1))).space).space =
          (boundaryComplex 2 (splittingDisk M q.1.1 (hKM q.1.2.1))).space :=
      restrict_subcomplex_space (secondDerived M) _
        (hR ▸ (boundaryComplex_faces_subset 2 _).trans
          (splittingDisk_faces_subset M (hKM q.1.2.1)))
    exact restrict_closure_sdiff_of_restrict_spaces hbd hKspace

end DifferentialGeometry.Topology.PiecewiseLinear
end CompactDualSubcomplex
