/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PushManifold

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_push_boundary_ball_of_boundary_param
    {C D N : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsPLBall 3 C)
    {r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDC : D ⊆ frontier C) (hN : IsPolyhedron N)
    (hCN : C \ (r '' stdSimplexBoundary 2) ⊆ interior N) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn h univ univ ∧ h '' D = closure (frontier C \ D) ∧
        EqOn h id Nᶜ := by
  exact (hasPushProperty_of_isSimplyEmbedded_frontier hC
    hC.isPLSphere_frontier.isSimplyEmbedded).2 D ⟨r, hr⟩ hDC |>.2.2.2 r hr N hN hCN

end DifferentialGeometry.Topology.PiecewiseLinear
