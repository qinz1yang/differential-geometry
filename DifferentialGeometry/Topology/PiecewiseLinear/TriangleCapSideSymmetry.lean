/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ParameterizedTriangleCap

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem levelPolygons_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (f : E → ℝ) (r : ℝ) :
    levelPolygons S (fun x => -f x) (-r) = levelPolygons S f r := by
  ext J
  simp only [levelPolygons, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hJ, hsub⟩
    exact ⟨hJ, fun x hx => by
      simpa only [mem_inter_iff, Set.mem_ofPred_eq, neg_inj] using hsub hx⟩
  · rintro ⟨hJ, hsub⟩
    exact ⟨hJ, fun x hx => by
      simpa only [mem_inter_iff, Set.mem_ofPred_eq, neg_inj] using hsub hx⟩

theorem heightSingularPoints_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (f : E → ℝ) :
    heightSingularPoints S (fun x => -f x) = heightSingularPoints S f := by
  ext p
  simp only [heightSingularPoints, Set.mem_ofPred_eq, neg_inj]

end DifferentialGeometry.Topology.PiecewiseLinear
