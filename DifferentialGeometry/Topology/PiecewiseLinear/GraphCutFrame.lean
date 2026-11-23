/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GraphArcSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphPatches
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphResidualSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCutBoundaries
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCutCellRecognition
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphSplitBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryComplementCover
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCellSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphTetrahedronBoundary

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem graphCutFamily_isCutFrame
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}
    {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    (hU : IsOpen U) (hK : IsCombinatorialManifold 3 𝒦.complex)
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) :
    CutFrame U 𝒦 𝒦' (graphCutFamily 𝒦 𝒦')
      (fun l => ⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') l \ {l},
        graphCutFamily 𝒦 𝒦' m) := by
  refine ⟨hK, hsub, hmap, ?_, fun _ => rfl,
    graphCutFamily_inter_eq_iUnion_common_faces hsub hmap,
    graphCutFamily_subset_eq_or_dim_lt hU hsub hmap hK',
    graphCutFamily_source_clauses hsub hmap hK.isCombinatorialManifoldWithBoundary⟩
  intro l
  cases l with
  | vertexBall w =>
      have hV := isPLCellOn_graphVertexCell hsub hmap
        hK'.isCombinatorialManifoldWithBoundary w
      rwa [graphVertexBoundary_eq_iUnion_proper_faces hU hsub hmap
        hK.isCombinatorialManifoldWithBoundary hK'] at hV
  | tetraBall t =>
      exact isPLCellOn_graphResidualTetrahedron_proper_faces hU hsub hmap
        hK.isCombinatorialManifoldWithBoundary hK' t
  | splitDisk e =>
      exact isPLCellOn_graphSplitCell_proper_faces hsub hmap
        hK.isCombinatorialManifoldWithBoundary hK' e
  | faceDisk s => exact isPLCellOn_graphResidualTriangle_proper_faces hsub hmap s
  | patch p => exact isPLCellOn_graphPatch_proper_faces hsub hmap hK' p
  | faceArc a => exact isPLCellOn_graphFaceArc_proper_faces hsub hmap hK' a
  | edgeArc i =>
      exact isPLCellOn_graphEdgeArc_proper_faces hsub hmap
        hK.isCombinatorialManifoldWithBoundary hK' i
  | markedPoint p => exact isPLCellOn_graphMarkedPoint_proper_faces hsub hmap hK' p

end DifferentialGeometry.Topology.PiecewiseLinear
