/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedSourceProduct
public import Mathlib.Analysis.Convolution
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHalfSpace
import all DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedSourceProduct

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isPLHalfSpacePairAt_crossingProductSide (z : EuclideanSpace ℝ (Fin 3)) :
    IsPLHalfSpacePairAt crossingProductSide (frontier crossingProductSide) z := by
  simpa [crossingProductSide, crossingProductBox] using
    isPLHalfSpacePairAt_box (a := -3) (b := 2) (c := -3) (d := 5) (e := 0) (f := 1)
      (by norm_num) (by norm_num) (by norm_num) z

theorem isPLBoundarySide_crossingProductCell :
    IsPLBoundarySide crossingProductCell crossingProductSide (frontier crossingProductSide) := by
  refine ⟨image_subset_iff.mpr crossingProductCell_mapsTo_side,
    isCompact_crossingProductSide.isClosed, isClosed_frontier, ?_,
    fun z _ => isPLHalfSpacePairAt_crossingProductSide z⟩
  rintro y ⟨x, ⟨hx, hnot⟩, rfl⟩
  have hside := crossingProductCell_mapsTo_side hx
  by_contra hint
  apply hnot
  rw [← crossingProductCell_preimage_frontier_side]
  exact ⟨hx, ⟨subset_closure hside, hint⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
