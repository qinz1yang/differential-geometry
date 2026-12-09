/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Collar.Bicollar.BicollarLocalSide
public import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed
public import DifferentialGeometry.Topology.PiecewiseLinear.BicollarEmbedding

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLBall.exists_mem_nhds_of_inter_frontier_subset {V R O : Set E3} (hV : IsPLBall 3 V)
    (hR : IsPLBall 3 R) (hO : IsOpen O) (hRO : O ∩ frontier R ⊆ V)
    (hint : Disjoint (interior R) (interior V)) {y : E3} (hyO : y ∈ O) (hyR : y ∈ R)
    (hyV : y ∈ frontier V) : ∃ U ∈ 𝓝 y, U ∩ frontier V ⊆ R ∧ U \ V ⊆ interior R := by
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  have hVreg : V ⊆ closure (interior V) := by
    rw [hV.closure_interior_of_finrank hdim]
  have hRreg : closure (interior R) = R := hR.closure_interior_of_finrank hdim
  let _ : LocallyConnectedSpace (frontier V) :=
    hV.isPLSphere_frontier.isPolyhedron.locallyConnectedSpace
  exact IsBicollared.exists_mem_nhds_of_inter_frontier_subset hV.isBicollared_frontier
    hV.isPolyhedron.isClosed hR.isPolyhedron.isClosed hVreg hO hRO hint hyO
    (hRreg.symm ▸ hyR) hyV

end DifferentialGeometry.Topology.PiecewiseLinear
