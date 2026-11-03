/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.Star
public import DifferentialGeometry.Topology.Homology.EuclideanComplement

@[expose] public section

open Set Metric

namespace DifferentialGeometry.Topology

theorem subsingleton_integralFirstHomology_complement_of_bounded_starConvex
    {C : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ C) (hC : StarConvex ℝ p C) (hb : Bornology.IsBounded C) :
    Subsingleton (integralSingularHomology 1 (Cᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :=
  subsingleton_integralFirstHomology_complement_of_bounded_starConvex_of_three_le
    (by norm_num) hp hC hb

end DifferentialGeometry.Topology
