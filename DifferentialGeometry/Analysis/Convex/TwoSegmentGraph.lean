module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Set

theorem mem_segment_union_iff_coord_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ᵃ[ℝ] (ℝ × ℝ)) {a v w p : E}
    (ha : e a = 0) (hv : (e v).1 < 0) (hw : 0 < (e w).1)
    (hp : (e v).1 < (e p).1 ∧ (e p).1 < (e w).1) :
    (p ∈ segment ℝ a v ∪ segment ℝ a w) ↔
      (e p).2 = (e v).2 / (e v).1 * ((e p).1 - max (e p).1 0) +
        (e w).2 / (e w).1 * max (e p).1 0 := by
  have hline (q : E) (t : ℝ) :
      e (AffineMap.lineMap a q t) = AffineMap.lineMap (e a) (e q) t :=
    e.toAffineMap.apply_lineMap a q t
  have hsegment (q : E) (hq : (e q).1 ≠ 0) {p : E}
      (hxp : 0 ≤ (e p).1 / (e q).1) (hxp1 : (e p).1 / (e q).1 ≤ 1)
      (hyp : (e p).2 = (e q).2 / (e q).1 * (e p).1) : p ∈ segment ℝ a q := by
    have heq : p = AffineMap.lineMap a q ((e p).1 / (e q).1) := by
      apply e.injective
      rw [hline, ha, AffineMap.lineMap_apply_module]
      apply Prod.ext
      · change (e p).1 = (1 - (e p).1 / (e q).1) * 0 +
          ((e p).1 / (e q).1) * (e q).1
        rw [mul_zero, zero_add, div_mul_cancel₀ _ hq]
      · change (e p).2 = (1 - (e p).1 / (e q).1) * 0 +
          ((e p).1 / (e q).1) * (e q).2
        rw [mul_zero, zero_add, hyp]
        ring
    rw [heq]
    exact lineMap_mem_segment ℝ a q ⟨hxp, hxp1⟩
  constructor
  · rintro (hpv | hpw)
    · rw [segment_eq_image_lineMap] at hpv
      obtain ⟨t, ht, rfl⟩ := hpv
      rw [hline, ha, AffineMap.lineMap_apply_module]
      change (1 - t) * 0 + t * (e v).2 =
        (e v).2 / (e v).1 * (((1 - t) * 0 + t * (e v).1) -
          max ((1 - t) * 0 + t * (e v).1) 0) +
        (e w).2 / (e w).1 * max ((1 - t) * 0 + t * (e v).1) 0
      simp only [mul_zero, zero_add]
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht.1 hv.le),
        sub_zero, mul_zero, add_zero]
      field_simp [hv.ne]
    · rw [segment_eq_image_lineMap] at hpw
      obtain ⟨t, ht, rfl⟩ := hpw
      rw [hline, ha, AffineMap.lineMap_apply_module]
      change (1 - t) * 0 + t * (e w).2 =
        (e v).2 / (e v).1 * (((1 - t) * 0 + t * (e w).1) -
          max ((1 - t) * 0 + t * (e w).1) 0) +
        (e w).2 / (e w).1 * max ((1 - t) * 0 + t * (e w).1) 0
      simp only [mul_zero, zero_add]
      rw [max_eq_left (mul_nonneg ht.1 hw.le),
        sub_self, mul_zero, zero_add]
      field_simp [hw.ne']
  · intro h
    by_cases hx : (e p).1 ≤ 0
    · rw [max_eq_right hx, sub_zero, mul_zero, add_zero] at h
      exact Or.inl (hsegment v hv.ne (div_nonneg_of_nonpos hx hv.le)
        ((div_le_one_of_neg hv).mpr hp.1.le) h)
    · have hx : 0 < (e p).1 := lt_of_not_ge hx
      rw [max_eq_left hx.le, sub_self, mul_zero, zero_add] at h
      exact Or.inr (hsegment w hw.ne' (div_nonneg hx.le hw.le)
        ((div_le_one hw).mpr hp.2.le) h)

end DifferentialGeometry.Analysis
