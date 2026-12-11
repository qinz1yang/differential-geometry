module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import DifferentialGeometry.Geometry.Metric.RadialConeData

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped NNReal RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Metric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem radialConeKernel_zero_eq_inner (x y : V) :
    radialConeKernel (0 : V) x y = ⟪x, y⟫ := by
  unfold radialConeKernel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, zero_sub, zero_sub, norm_neg, norm_neg,
    norm_sub_sq_real]
  ring

variable (V) in
def RadialConeData.ofInnerProductSpace : RadialConeData (0 : V) where
  map t x := (t : ℝ) • x
  map_zero x := by simp
  map_one x := by simp
  dist_sq s t x y := by
    rw [radialConeKernel_zero_eq_inner, dist_eq_norm, dist_eq_norm, dist_eq_norm, zero_sub,
      zero_sub, norm_neg, norm_neg, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left,
      inner_smul_right, Real.norm_of_nonneg s.coe_nonneg, Real.norm_of_nonneg t.coe_nonneg]
    simp only [RCLike.conj_to_real]
    ring

@[simp] theorem RadialConeData.ofInnerProductSpace_map (t : ℝ≥0) (x : V) :
    (RadialConeData.ofInnerProductSpace V).map t x = (t : ℝ) • x :=
  rfl

end DifferentialGeometry.Geometry.Metric
