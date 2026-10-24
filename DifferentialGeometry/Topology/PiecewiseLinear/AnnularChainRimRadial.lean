/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Tactic
import DifferentialGeometry.Topology.Simplex.BoundaryRetraction
import DifferentialGeometry.Topology.Simplex.RadialSection

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Simplex

theorem exists_open_simplex_radial_section :
    ∃ s : C(boundary (Fin 3), {x : punctured (Fin 3) | ∀ i, 0 < x.val.val i}),
      ∀ b, radialRetraction (s b).val = b := by
  simpa using exists_openSimplex_radialSection 2

end DifferentialGeometry.Topology.PiecewiseLinear
