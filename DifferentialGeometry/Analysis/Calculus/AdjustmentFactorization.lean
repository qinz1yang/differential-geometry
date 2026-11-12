module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def adjustmentMap (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (P : H → H) (ψ : H → ℝ) : H → H :=
  fun x => x + ψ x • (P (Q.starProjection x) - Q.starProjection x)

theorem adjustmentMap_apply (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (P : H → H) (ψ : H → ℝ) (x : H) :
    adjustmentMap Q P ψ x = x + ψ x • (P (Q.starProjection x) - Q.starProjection x) := rfl

theorem norm_adjustmentMap_sub_le (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (a : H → H) (ψ : H → ℝ) (z : H) (hψ : ψ z ∈ Icc (0 : ℝ) 1) :
    ‖adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z - z‖ ≤
      ‖Q.starProjection (a (Q.starProjection z)) - Q.starProjection z‖ := by
  rw [adjustmentMap_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hψ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hψ.2

theorem adjustmentMap_eq_of_notMem_tsupport (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (a : H → H) (ψ : H → ℝ) {z : H} (hz : z ∉ tsupport ψ) :
    adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z = z := by
  rw [adjustmentMap_apply, image_eq_zero_of_notMem_tsupport hz, zero_smul, add_zero]

end DifferentialGeometry.Analysis
