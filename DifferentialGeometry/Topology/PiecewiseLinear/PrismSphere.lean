/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PrismBoundary

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.isPLSphere_prism_boundary {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) {a b : ℝ} (hab : a < b) :
    IsPLSphere 2 (D ×ˢ {a, b} ∪ (r '' stdSimplexBoundary 2) ×ˢ Icc a b) := by
  exact IsPLBall.isPLSphere_prism_boundary ⟨r, hr⟩ hr hab

end DifferentialGeometry.Topology.PiecewiseLinear
