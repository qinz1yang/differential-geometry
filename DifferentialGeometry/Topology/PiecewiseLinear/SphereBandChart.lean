/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import DifferentialGeometry.Topology.Manifold.SphereDirection
import DifferentialGeometry.Topology.Manifold.Sphere.PolarChart

open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.Manifold

theorem exists_sphereProd_band_openPartialHomeomorph {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 3 / 2) :
    ∃ j : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ)
      (EuclideanSpace ℝ (Fin 2)),
      j.source = univ ∧ j.target = {w | |‖w‖ - 3 / 2| < ε} ∧
      ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ j univ ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ j.symm j.target ∧
      ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
        j '' (univ ×ˢ Icc (0 : ℝ) 1) = {w | 3 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2 + ε * κ} := by
  exact DifferentialGeometry.Topology.Manifold.exists_sphereProd_band_openPartialHomeomorph
    (m := 1) (r := 3 / 2) hε hε1

end DifferentialGeometry.Topology.PiecewiseLinear
