/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CompactVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.ResidualCover

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem compact_cut_primary_cover {K : Geometry.SimplicialComplex ℝ E3}
    (hcoface : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4) (N : Set E3) :
    N ∪ (⋃ t : CompactSimplexIndex K 4,
      closure (convexHull ℝ (t.1 : Set E3) \ N)) = K.space ∪ N :=
  space_union_iUnion_residualCell_eq K 3 hcoface N

theorem IsCombinatorialManifoldWithBoundary.compact_dual_cut_cover
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    let L := restrict K (section34CompactGraphSkeleton K)
    let N := ⋃ v ∈ K.vertices, (graphDualCell M L v).space
    N ∪ (⋃ t : CompactSimplexIndex K 4,
      closure (convexHull ℝ (t.1 : Set E3) \ N)) = K.space ∪ N := by
  dsimp only
  exact compact_cut_primary_cover (fun _ hs => hK.exists_face_superset_card_eq hs) _

end DifferentialGeometry.Topology.PiecewiseLinear
