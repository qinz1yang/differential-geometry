module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem smul_le_of_abs_sub_le_of_nonneg
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {H B : LinearMap.BilinForm ℝ V}
    (hH : ∀ v, 0 ≤ H v v)
    {δ : ℝ}
    (h : ∀ v w, |B v w - H v w| ≤ δ * Real.sqrt (H v v) * Real.sqrt (H w w))
    (v : V) : (1 - δ) * H v v ≤ B v v ∧ B v v ≤ (1 + δ) * H v v := by
  have hHnonneg : 0 ≤ H v v := hH v
  have hdiag : |B v v - H v v| ≤ δ * H v v := by
    calc |B v v - H v v| ≤ δ * Real.sqrt (H v v) * Real.sqrt (H v v) := h v v
      _ = δ * (Real.sqrt (H v v) * Real.sqrt (H v v)) := by ring
      _ = δ * H v v := by rw [Real.mul_self_sqrt hHnonneg]
  constructor <;> nlinarith [abs_le.mp hdiag]

theorem smul_le_of_abs_sub_le
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {H B : LinearMap.BilinForm ℝ V}
    (hH : ∀ v, v ≠ 0 → 0 < H v v)
    {δ : ℝ}
    (h : ∀ v w, |B v w - H v w| ≤ δ * Real.sqrt (H v v) * Real.sqrt (H w w))
    (v : V) : (1 - δ) * H v v ≤ B v v ∧ B v v ≤ (1 + δ) * H v v := by
  refine smul_le_of_abs_sub_le_of_nonneg (H := H) (B := B) ?_ h v
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hH x hx).le

end DifferentialGeometry.Analysis
