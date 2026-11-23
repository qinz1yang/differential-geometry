/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CompactVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.DualCells
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary.Defs
public import DifferentialGeometry.Topology.PiecewiseLinear.Mesh
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSubcomplexTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
noncomputable def compactDualVertexBall (M K : Geometry.SimplicialComplex ℝ E3)
    (w : CompactVertexIndex K K) : Set E3 :=
  (graphDualCell M (restrict K (compactGraphSkeleton K))
    (w.1.centroid ℝ id)).space

open Classical in
noncomputable def compactDualSplitDisk (M K : Geometry.SimplicialComplex ℝ E3)
    (hKM : K.faces ⊆ M.faces) (e : CompactEdgeIndex K K) : Set E3 :=
  (splittingDisk M e.1 (hKM e.2.1)).space

open Classical in
noncomputable def compactDualNeighborhood (M K : Geometry.SimplicialComplex ℝ E3) : Set E3 :=
  ⋃ v ∈ K.vertices, (graphDualCell M (restrict K (compactGraphSkeleton K)) v).space

noncomputable def compactDualResidualCell (M K : Geometry.SimplicialComplex ℝ E3)
    (s : Finset E3) : Set E3 :=
  closure (convexHull ℝ (s : Set E3) \ compactDualNeighborhood M K)

open Classical in
noncomputable def compactDualCutCell (M K : Geometry.SimplicialComplex ℝ E3)
    (hKM : K.faces ⊆ M.faces) : CompactLabelOf K K → Set E3
  | .vertexBall w => compactDualVertexBall M K w
  | .tetraBall t => compactDualResidualCell M K t.1
  | .splitDisk e => compactDualSplitDisk M K hKM e
  | .faceDisk s => compactDualResidualCell M K s.1
  | .patch x => compactDualResidualCell M K x.1.1.1 ∩ compactDualVertexBall M K x.1.2
  | .faceArc a => compactDualVertexBall M K a.1.2 ∩ compactDualResidualCell M K a.1.1.1
  | .edgeArc i => compactDualResidualCell M K i.1.1.1 ∩ compactDualSplitDisk M K hKM i.1.2
  | .markedPoint p => compactDualSplitDisk M K hKM p.1.2 ∩
      compactDualResidualCell M K p.1.1.1
  | .outerFace o => closure (frontier (compactDualVertexBall M K o.1) \
      (K.space ∪ ⋃ e : CompactEdgeIndex K K, compactDualSplitDisk M K hKM e))
  | .outerArc q => closure
      ((boundaryComplex 2 (splittingDisk M q.1.1 (hKM q.1.2.1))).space \ K.space)

open Classical in
noncomputable def compactDualCutBoundary (M K : Geometry.SimplicialComplex ℝ E3)
    (hKM : K.faces ⊆ M.faces) (l : CompactLabelOf K K) : Set E3 :=
  (boundaryComplex (boundedDim l)
    (restrict (secondDerived M) (compactDualCutCell M K hKM l))).space

end DifferentialGeometry.Topology.PiecewiseLinear
