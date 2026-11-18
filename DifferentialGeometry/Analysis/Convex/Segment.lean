module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis

theorem segment_prod_const_snd {c x₁ x₂ : ℝ} :
    segment ℝ ((x₁, c) : ℝ × ℝ) (x₂, c) = segment ℝ x₁ x₂ ×ˢ {c} := by
  ext ⟨x, y⟩
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  constructor
  · rintro ⟨s, hs, he⟩
    simp only [AffineMap.lineMap_apply_module, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Prod.mk.injEq] at he
    refine ⟨⟨s, hs, ?_⟩, ?_⟩
    · simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
      exact he.1
    · change y = c
      rw [← he.2]
      ring
  · rintro ⟨⟨s, hs, he⟩, hy⟩
    refine ⟨s, hs, ?_⟩
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul] at he
    simp only [AffineMap.lineMap_apply_module, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Prod.mk.injEq]
    refine ⟨he, ?_⟩
    have : y = c := hy
    rw [this]
    ring

end DifferentialGeometry.Analysis

end
