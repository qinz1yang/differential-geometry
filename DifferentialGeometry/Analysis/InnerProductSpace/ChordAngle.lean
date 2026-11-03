module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem sqrt_bilin_self_sub_le_arccos
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : LinearMap.BilinForm ℝ V)
    (hsym : ∀ v w, H v w = H w v)
    (hpsd : ∀ v, 0 ≤ H v v)
    {v w : V} (hv : H v v = 1) (hw : H w w = 1) :
    Real.sqrt (H (v - w) (v - w)) ≤ Real.arccos (H v w) := by
  let c := H v w
  have hc2 : c ^ 2 ≤ 1 := by
    have hq : 0 ≤ H (v - c • w) (v - c • w) := hpsd _
    have he : H (v - c • w) (v - c • w) = 1 - c ^ 2 := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hv, hw, hsym w v]
      ring
    nlinarith
  have hcs : |c| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (c + 1), sq_nonneg (c - 1)]
  have hcos : Real.cos (Real.arccos c) = c :=
    Real.cos_arccos (abs_le.mp hcs).1 (abs_le.mp hcs).2
  have hbound := Real.one_sub_sq_div_two_le_cos (x := Real.arccos c)
  rw [hcos] at hbound
  have hexp : H (v - w) (v - w) = 2 - 2 * c := by
    simp only [map_sub, LinearMap.sub_apply, hv, hw, hsym w v]
    ring
  rw [Real.sqrt_le_left (Real.arccos_nonneg _), hexp]
  linarith

theorem norm_sub_le_arccos_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖v - w‖ ≤ Real.arccos (inner ℝ v w) := by
  have hv' : innerₗ V v v = 1 := by
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq, hv]
    norm_num
  have hw' : innerₗ V w w = 1 := by
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq, hw]
    norm_num
  have h := sqrt_bilin_self_sub_le_arccos (H := innerₗ V)
    (fun x y => by simpa only [innerₗ_apply_apply] using (real_inner_comm x y).symm)
    (fun x => by simp) hv' hw'
  have h' : Real.sqrt (inner ℝ (v - w) (v - w)) ≤ Real.arccos (inner ℝ v w) := by
    simpa only [innerₗ_apply_apply] using h
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg (v - w))] at h'
  exact h'

end DifferentialGeometry.Analysis.InnerProductSpace
