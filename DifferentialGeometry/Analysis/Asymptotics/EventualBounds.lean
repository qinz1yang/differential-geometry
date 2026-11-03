module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter

namespace DifferentialGeometry.Analysis

theorem eventually_le_mul_of_forall_nat_mul_le
    {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : ∀ x, 0 ≤ f x)
    (h : ∀ m : ℕ, ∀ᶠ x in l, ((m : ℝ) + 1) * f x ≤ g x)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x in l, f x ≤ C * g x := by
  obtain ⟨m, hm⟩ := exists_nat_ge C⁻¹
  filter_upwards [h m] with x hx
  have hm1 : 1 ≤ C * ((m : ℝ) + 1) := by
    have hm' : C⁻¹ ≤ (m : ℝ) + 1 := by linarith
    calc (1 : ℝ) = C * C⁻¹ := (mul_inv_cancel₀ hC.ne').symm
      _ ≤ C * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hm' hC.le
  have hpos : 0 < C * ((m : ℝ) + 1) := lt_of_lt_of_le one_pos hm1
  have hinv : (C * ((m : ℝ) + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hfx := hf x
  calc f x = (C * ((m : ℝ) + 1))⁻¹ * (C * ((m : ℝ) + 1) * f x) := by
        field_simp
    _ ≤ 1 * (C * ((m : ℝ) + 1) * f x) :=
        mul_le_mul_of_nonneg_right hinv (mul_nonneg hpos.le hfx)
    _ = C * (((m : ℝ) + 1) * f x) := by ring
    _ ≤ C * g x := mul_le_mul_of_nonneg_left hx hC.le

end DifferentialGeometry.Analysis
