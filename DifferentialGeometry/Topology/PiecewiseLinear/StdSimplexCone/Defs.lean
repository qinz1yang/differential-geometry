/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.Defs.Basic

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Std

variable (n : ℕ)

noncomputable def stdVertices : Finset (Fin (n + 2) → ℝ) :=
  Finset.univ.image fun i : Fin (n + 2) => (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ)

noncomputable def stdCenter : Fin (n + 2) → ℝ := fun _ => ((n : ℝ) + 2)⁻¹

end Std

end DifferentialGeometry.Topology.PiecewiseLinear
