/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
import DifferentialGeometry.Topology.Homology.EuclideanComplement

open Set Metric

namespace DifferentialGeometry.Topology

theorem subsingleton_integralFirstHomology_complement_point
    (p : EuclideanSpace ℝ (Fin 3)) :
    Subsingleton
      (integralSingularHomology 1
        ({p}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :=
  subsingleton_integralFirstHomology_complement_of_bounded_starConvex_of_three_le
    (n := 3) (C := {p}) (p := p) (by norm_num) (by simp) (starConvex_singleton p)
    Bornology.isBounded_singleton

end DifferentialGeometry.Topology
