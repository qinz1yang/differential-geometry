/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.FirstOrderExistence
import DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.LinearMapSmoothness
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Bijective.ChartCoverBijective
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartLocalPicard
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartOverlapUniqueness
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.IntegralCurveFromJointC1
import DifferentialGeometry.Topology.Homology.PathCones
import DifferentialGeometry.Topology.LoopSpace.UniformSmoothing
import DifferentialGeometry.Topology.Manifold.AddCircle.Descent
import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
import DifferentialGeometry.Topology.PiecewiseLinear.BallPairSimplex
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDiskPersistence
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryLinkDirections
import DifferentialGeometry.Topology.PiecewiseLinear.ChartLocalApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.CompactRelativeApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.FiniteBallUnion
import DifferentialGeometry.Topology.PiecewiseLinear.GraphDualCellIncidence
import DifferentialGeometry.Topology.PiecewiseLinear.InwardPushComposition
import DifferentialGeometry.Topology.PiecewiseLinear.LevelConvexification
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SurfaceNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.NonseparatingPolygonCarrier
import DifferentialGeometry.Topology.PiecewiseLinear.ParametricTriangleHeightCut
import DifferentialGeometry.Topology.PiecewiseLinear.TubeApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.CompactCellSeparation
import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualTraces
import DifferentialGeometry.Topology.PiecewiseLinear.CompactPatchRecognition
import DifferentialGeometry.Topology.PiecewiseLinear.CellDiagramApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.SeparatingPolygonDisk
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexSlabDeletion
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceEssentialDisk
import DifferentialGeometry.Topology.PiecewiseLinear.TameNestedCells
import DifferentialGeometry.Topology.PiecewiseLinear.TaperedInwardPush
import DifferentialGeometry.Topology.PiecewiseLinear.VertexSectionRegularity
import DifferentialGeometry.Topology.PlanarJordan.ClosedInterior
import DifferentialGeometry.Topology.SimplicialComplex.EdgeGraph
import DifferentialGeometry.Topology.VectorField.DiffeomorphLinearization
import DifferentialGeometry.Topology.VectorField.Linearization
import DifferentialGeometry.Topology.PiecewiseLinear.DualCutCells.GraphDualCellDecomposition
import DifferentialGeometry.Topology.PiecewiseLinear.DualCutCells.TetraBuffer
import DifferentialGeometry.Topology.PiecewiseLinear.PLBallThickening

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem isPLBall_compactDualTetra_union_vertexCells
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (t : CompactSimplexIndex K 4) :
    let L := restrict K (section34CompactGraphSkeleton K)
    IsPLBall 3 (compactDualResidualCell M K t.1 ∪
      ⋃ v ∈ (t.1 : Set E3), (graphDualCell M L v).space) := by
  dsimp only
  let L := restrict K (section34CompactGraphSkeleton K)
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
    let L := restrict K (section34CompactGraphSkeleton K)
    compactDualResidualCell M K t.1 ∪ ⋃ v ∈ (t.1 : Set E3), (graphDualCell M L v).space =
      convexHull ℝ (t.1 : Set E3) ∪ ⋃ v ∈ (t.1 : Set E3), (graphDualCell M L v).space := by
  dsimp only
  let L := restrict K (section34CompactGraphSkeleton K)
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
    let L := restrict K (section34CompactGraphSkeleton K)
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
    let L := restrict K (section34CompactGraphSkeleton K)
    ∃ B : Set E3, IsPLBall 3 B ∧ B ⊆ interior M.space ∧
      (convexHull ℝ (t.1 : Set E3) ∪
        ⋃ v ∈ (t.1 : Set E3), (graphDualCell M L v).space) ⊆ interior B ∧
      Disjoint B (K.vertices \ (t.1 : Set E3)) := by
  let : DecidableEq E3 := Classical.decEq E3
  dsimp only
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  let L := restrict K (section34CompactGraphSkeleton K)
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
    · exact hxF.2 (mem_of_mem_convexHull_of_singleton_mem K hxF.1 t.2.1 hxt)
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
