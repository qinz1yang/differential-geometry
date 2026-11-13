/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PseudoCellSplitting
public import DifferentialGeometry.Topology.PiecewiseLinear.Compact

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem pl_tube_approximation_extension : PLTubeApproximationExtension :=
  pl_tube_approximation_extension_of_tube_handle_and_local_disk tube_handle_decomposition_refinement pseudo_cell_local_disk
    orientable_loop_theorem_unbuffered

theorem pl_graph_embedding_approximation : PLGraphEmbeddingApproximation :=
  PLTubeApproximationExtension.toGraphApproximation pl_tube_approximation_extension

theorem pl_ball_embedding_approximation : PLBallEmbeddingApproximation :=
  pl_ball_embedding_approximation_of_neighborhood pl_tube_approximation_extension

end DifferentialGeometry.Topology.PiecewiseLinear
