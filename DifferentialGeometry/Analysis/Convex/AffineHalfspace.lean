module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Set

theorem mem_closure_inter_pos_of_affine_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →ᵃ[ℝ] ℝ) {U : Set E} (hU : IsOpen U)
    {p v : E} (hpU : p ∈ U) (hfp : f p = 0) (hfv : 0 < f v) :
    p ∈ closure (U ∩ {q | 0 < f q}) := by
  have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact (show (0 : ℝ) ≤ 0 from le_rfl)
  have hpImage : p ∈ closure ((AffineMap.lineMap p v) '' Set.Ioi (0 : ℝ)) := by
    have h := mem_closure_image (f := AffineMap.lineMap p v)
      AffineMap.lineMap_continuous.continuousAt hzero
    simpa only [AffineMap.lineMap_apply_zero] using h
  have hsub : (AffineMap.lineMap p v) '' Set.Ioi (0 : ℝ) ⊆ {q | 0 < f q} := by
    rintro q ⟨t, ht, rfl⟩
    change 0 < f (AffineMap.lineMap p v t)
    rw [AffineMap.apply_lineMap, hfp, AffineMap.lineMap_apply_ring, mul_zero, zero_add]
    exact mul_pos ht hfv
  exact hU.inter_closure ⟨hpU, closure_mono hsub hpImage⟩

end DifferentialGeometry.Analysis
