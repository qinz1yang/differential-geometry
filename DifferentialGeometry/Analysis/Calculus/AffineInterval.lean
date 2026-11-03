module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis

theorem exists_Icc_eq_preimage_affine {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s c a b : K) (hs : s ≠ 0) :
    ∃ l r : K, (fun z : K => s * z + c) ⁻¹' Icc a b = Icc l r ∧
      r - l = (b - a) / |s| := by
  have hpre : (fun z : K => s * z + c) ⁻¹' Icc a b =
      (fun z : K => s * z) ⁻¹' Icc (a - c) (b - c) := by
    ext z
    change (a ≤ s * z + c ∧ s * z + c ≤ b) ↔ (a - c ≤ s * z ∧ s * z ≤ b - c)
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  rcases lt_or_gt_of_ne hs with hs | hs
  · refine ⟨(b - c) / s, (a - c) / s, ?_, ?_⟩
    · rw [hpre, preimage_const_mul_Icc_of_neg _ _ hs]
    · rw [abs_of_neg hs]
      field_simp
      ring
  · refine ⟨(a - c) / s, (b - c) / s, ?_, ?_⟩
    · rw [hpre, preimage_const_mul_Icc₀ _ _ hs]
    · rw [abs_of_pos hs]
      field_simp
      ring

end DifferentialGeometry.Analysis
