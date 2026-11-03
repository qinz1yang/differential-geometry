module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem min_mul_inner_le_convexCombination {V : Type*} (S R : V → V → ℝ) {c χ : ℝ}
    (hR : ∀ v, 0 ≤ R v v)
    (h : ∀ v, c * R v v ≤ S v v) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (v : V) :
    min c 1 * R v v ≤ χ * S v v + (1 - χ) * R v v := by
  have hR0 : 0 ≤ R v v := hR v
  have hminc : min c 1 ≤ c := min_le_left _ _
  have hmin1 : min c 1 ≤ 1 := min_le_right _ _
  have h1 : χ * (c * R v v) ≤ χ * S v v :=
    mul_le_mul_of_nonneg_left (h v) hχ0
  have h2 : (1 - χ) * (min c 1 * R v v) ≤ (1 - χ) * R v v := by
    have hnon : 0 ≤ (1 - χ) * R v v := mul_nonneg (sub_nonneg.mpr hχ1) hR0
    calc
      (1 - χ) * (min c 1 * R v v) = min c 1 * ((1 - χ) * R v v) := by ring
      _ ≤ 1 * ((1 - χ) * R v v) :=
        mul_le_mul_of_nonneg_right hmin1 hnon
      _ = (1 - χ) * R v v := one_mul _
  calc
    min c 1 * R v v = χ * (min c 1 * R v v) + (1 - χ) * (min c 1 * R v v) := by ring
    _ ≤ χ * (c * R v v) + (1 - χ) * R v v := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hminc hR0) hχ0) h2
    _ ≤ χ * S v v + (1 - χ) * R v v := add_le_add h1 le_rfl

end DifferentialGeometry.Analysis.InnerProductSpace
