/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallComplement

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPolyhedron.sdiff_iUnion_interior_of_isPLBall
    {n : ℕ} {ι : Type*} [Finite ι]
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : ι → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hD : IsPolyhedron D) (hH : ∀ i, IsPLBall (n + 1) (H i)) :
    IsPolyhedron (D \ ⋃ i, interior (H i)) := by
  simpa using IsPolyhedron.sdiff_iUnion_interior_of_isPLBall_of_finrank (n := n) (by simp) hD hH

end DifferentialGeometry.Topology.PiecewiseLinear
