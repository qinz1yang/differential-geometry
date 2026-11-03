module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

namespace DifferentialGeometry
namespace Analysis
namespace InnerProductSpace

theorem norm_sq_le_norm_mul_norm_of_inner_eq_neg
    {H₁ : Type*} [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    {H₂ : Type*} [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {u : H₁} {v w : H₂} (h : ‖u‖ ^ 2 = -inner ℝ w v) :
    ‖u‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
  calc
    ‖u‖ ^ 2 = -inner ℝ w v := h
    _ ≤ |inner ℝ w v| := neg_le_abs _
    _ ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v

theorem norm_sq_le_norm_mul_of_inner_eq_neg
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u w : H} (h : ‖u‖ ^ 2 = -inner ℝ w u) :
    ‖u‖ ^ 2 ≤ ‖w‖ * ‖u‖ :=
  norm_sq_le_norm_mul_norm_of_inner_eq_neg h

theorem norm_le_norm_of_inner_eq_neg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u w : H} (h : ‖u‖ ^ 2 = -inner ℝ w u) (hu : u ≠ 0) :
    ‖u‖ ≤ ‖w‖ := by
  have hle := norm_sq_le_norm_mul_of_inner_eq_neg h
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  nlinarith

end InnerProductSpace
end Analysis
end DifferentialGeometry
