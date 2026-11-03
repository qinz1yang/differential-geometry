module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.BilinearForm.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Convex

theorem convex_setOf_bilinear_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (hnonneg : ∀ v, 0 ≤ B v v) (t : ℝ) : Convex ℝ {v : E | B v v ≤ t} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  change B x x ≤ t at hx
  change B y y ≤ t at hy
  change B (a • x + b • y) (a • x + b • y) ≤ t
  calc
    B (a • x + b • y) (a • x + b • y) =
        a * B x x + b * B y y - a * b * B (x - y) (x - y) := by
      simp only [map_add, map_smul, map_sub, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hsymm y x]
      have hb_eq : b = 1 - a := by linarith only [hab]
      rw [hb_eq]
      ring
    _ ≤ a * B x x + b * B y y :=
      sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (hnonneg (x - y)))
    _ ≤ a * t + b * t :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = t := by rw [← add_mul, hab, one_mul]

end DifferentialGeometry.Analysis.Convex
