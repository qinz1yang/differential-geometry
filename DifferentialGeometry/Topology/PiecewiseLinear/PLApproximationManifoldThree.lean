/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ApproximationManifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PLApproximationOfOpen
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSmoothingCompact
public import DifferentialGeometry.Topology.PiecewiseLinear.Terminal

@[expose] public section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem pl_approximation_of_open_set_embedding_three : PLApproximationOfOpenSetEmbedding.{u} 3 :=
  pl_approximation_of_open_set_embedding_of_cell_diagram cellDiagram

theorem pl_approximation_of_polyhedral_manifold_three : PLApproximationOfPolyhedralManifold.{u} 3 :=
  pl_approximation_three_of_open_set_embedding pl_approximation_of_open_set_embedding_three

theorem plApproximationManifold_three : PLApproximationManifold.{u} 3 :=
  plApproximationManifold_three_of_open pl_approximation_of_open_set_embedding_three

theorem plApproximation_three : PLApproximation.{u} 3 :=
  plApproximation_of_plApproximationManifold plApproximationManifold_three

theorem plSmoothingCompact_three : PLSmoothingCompact.{u} 3 :=
  plSmoothingCompact_of_plSmoothingModelCompact plSmoothingModelCompact_three

theorem exists_isManifold_three {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      letI := C
      IsManifold (𝓡 3) ∞ M :=
  exists_isManifold_of_plApproximation_of_plSmoothingCompact plApproximation_three
    plSmoothingCompact_three

end DifferentialGeometry.Topology.PiecewiseLinear
