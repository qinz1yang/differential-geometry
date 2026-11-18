module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem norm_single_sub (a : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    ‖EuclideanSpace.single 0 a - v‖ = |a - v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  simp

theorem abs_row_apply_le {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (hA : ‖A‖ ≤ 1)
    (v : EuclideanSpace ℝ (Fin m)) : |A v 0| ≤ ‖v‖ := by
  have h0 : ‖A v 0‖ ≤ ‖A v‖ := PiLp.norm_apply_le (A v) 0
  rw [Real.norm_eq_abs] at h0
  calc |A v 0| ≤ ‖A v‖ := h0
    _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg v)
    _ = ‖v‖ := one_mul _

theorem abs_row_sub_div_le {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (hA : ‖A‖ ≤ 1)
    (d p q : EuclideanSpace ℝ (Fin m)) (ℓ : ℝ) :
    |A d 0 - (A q 0 - A p 0) / ℓ| ≤ ‖d - ℓ⁻¹ • (q - p)‖ := by
  have he : A d 0 - (A q 0 - A p 0) / ℓ = A (d - ℓ⁻¹ • (q - p)) 0 := by
    simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact abs_row_apply_le A hA _

theorem abs_euclid_one_sub_le (u w : EuclideanSpace ℝ (Fin 2)) : |u 1 - w 1| ≤ ‖u - w‖ := by
  have h := PiLp.norm_apply_le (u - w) 1
  rw [Real.norm_eq_abs] at h
  exact h

end DifferentialGeometry.Analysis
