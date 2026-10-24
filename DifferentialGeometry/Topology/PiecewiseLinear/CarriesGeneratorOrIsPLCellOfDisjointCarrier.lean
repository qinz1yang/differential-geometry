/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.NonseparatingPolygonCarrier
import DifferentialGeometry.Topology.PiecewiseLinear.SeparatingPolygonDisk
import DifferentialGeometry.Topology.PiecewiseLinear.TorusCircleDichotomy

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem carriesGenerator_or_exists_isPLCell_of_polygon_disjoint_carrier
    {S K G : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsCombinatorialSolidTorus S)
    (hK : IsPLSphere 1 K) (hKS : K ⊆ frontier S) (hKgen : CarriesFundamentalGroupOnto K S)
    (hG : IsPLSphere 1 G) (hGS : G ⊆ frontier S) (hGK : Disjoint G K) :
    CarriesFundamentalGroupOnto G S ∨
      ∃ (Δ : Set (EuclideanSpace ℝ (Fin 3))) (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ frontier S ∧
          G = r '' stdSimplexBoundary 2 := by
  rcases carriesFundamentalGroupOnto_or_boundsDiskIn_of_disjoint hS.1 hS.isPLTorus_frontier
    hK hKS hKgen hG hGS hGK with h | h
  · exact Or.inl h
  · exact Or.inr h

end DifferentialGeometry.Topology.PiecewiseLinear
