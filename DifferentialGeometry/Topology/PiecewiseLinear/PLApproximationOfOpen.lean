/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.Endgame
public import DifferentialGeometry.Topology.PiecewiseLinear.PLApproximationInwardPush
public import DifferentialGeometry.Topology.PiecewiseLinear.OpenSourceReduction

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem pl_approximation_three_of_open_set_embedding : PLApproximationOfOpenSetEmbedding.{u} 3 → PLApproximationOfPolyhedralManifold.{u} 3 :=
  pl_approximation_of_inward_push_and_open_embedding pl_inward_push_three

theorem plApproximationManifold_three_of_open :
    PLApproximationOfOpenSetEmbedding.{u} 3 → PLApproximationManifold.{u} 3 :=
  fun hopen => pl_approximation_manifold_three_of_polyhedral_manifold (pl_approximation_three_of_open_set_embedding hopen)

end DifferentialGeometry.Topology.PiecewiseLinear
