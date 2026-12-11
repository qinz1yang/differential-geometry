/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.FiniteCollaredTrace.Defs
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleCollar

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure HasFiniteCollaredTrace (L T : Set E3) : Prop where
  isPolyhedron : IsPolyhedron L
  finiteTrace : (traceCircles L T).Finite
  traceCover : L ∩ T = ⋃ G ∈ traceCircles L T, G
  circleCollar : ∀ G ∈ traceCircles L T, HasPLCircleCollar L G

theorem HasFiniteCollaredTrace.exists_innermost_disk_neighborhood {L T O : Set E3}
    (h : HasFiniteCollaredTrace L T) (hT : IsPLTorus T)
    (hO : IsOpen O) (hTO : T ⊆ O)
    (hnull : ∃ G ∈ traceCircles L T, boundsDiskIn G T) :
    ∃ (G Δ Ω : Set E3) (r : (Fin 3 → ℝ) → E3),
      G ∈ traceCircles L T ∧ IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧
      Δ ⊆ T ∧ r '' stdSimplexBoundary 2 = G ∧ IsOpen Ω ∧ Δ ⊆ Ω ∧ Ω ⊆ O ∧
      Δ ∩ L = G ∧ Ω ∩ L ∩ T ⊆ G ∧
      ∀ J ∈ traceCircles L T, J ≠ G → Disjoint Ω J :=
  hT.exists_innermost_disk_neighborhood h.finiteTrace h.traceCover hO hTO hnull

end DifferentialGeometry.Topology.PiecewiseLinear
