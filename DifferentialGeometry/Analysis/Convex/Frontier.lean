module

public import Mathlib.Analysis.Normed.Module.Convex
public import DifferentialGeometry.Topology.PiecewiseLinear.Cone

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis.Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isRadiallyInjective_of_openSegment_subset {S U : Set E} {p : E}
    (hdisj : Disjoint S U)
    (hseg : ∀ x ∈ S, ∀ t : ℝ, 0 < t → t < 1 → p + t • (x - p) ∈ U) :
    DifferentialGeometry.Topology.PiecewiseLinear.IsRadiallyInjective p S := by
  intro x hx y hy t ht hyx
  rcases lt_trichotomy t 1 with hlt | heq | hgt
  · have hyU : y ∈ U := by
      rw [hyx]
      exact hseg x hx t ht hlt
    exact (hdisj.le_bot ⟨hy, hyU⟩).elim
  · rw [hyx, heq, one_smul, add_sub_cancel]
  · have hxU : x ∈ U := by
      have hxy : x = p + t⁻¹ • (y - p) := by
        rw [hyx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
          add_sub_cancel]
      rw [hxy]
      exact hseg y hy t⁻¹ (inv_pos.mpr ht) (inv_lt_one_of_one_lt₀ hgt)
    exact (hdisj.le_bot ⟨hx, hxU⟩).elim

theorem isRadiallyInjective_frontier {C : Set E} (hC : Convex ℝ C) {p : E}
    (hp : p ∈ interior C) :
    DifferentialGeometry.Topology.PiecewiseLinear.IsRadiallyInjective p (frontier C) := by
  refine isRadiallyInjective_of_openSegment_subset (U := interior C) ?_ ?_
  · rw [Set.disjoint_left]
    intro x hx hxint
    exact hx.2 hxint
  · intro x hx t ht0 ht1
    refine hC.openSegment_closure_interior_subset_interior hx.1 hp ?_
    refine ⟨t, 1 - t, ht0, sub_pos.mpr ht1, by ring, ?_⟩
    module

end DifferentialGeometry.Analysis.Convex
