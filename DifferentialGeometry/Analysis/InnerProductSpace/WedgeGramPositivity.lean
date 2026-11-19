module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower

@[expose] public section

open scoped RealInnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem sum_mul_inner_wedge_nonneg {F ι : Type*} [NormedAddCommGroup F]
    [_root_.InnerProductSpace ℝ F] [Fintype ι] (V W : ι → F) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      (⟪W i, W j⟫ * ⟪V i, V j⟫ - ⟪V i, W j⟫ * ⟪W i, V j⟫) := by
  let S := Submodule.span ℝ (Set.range V ∪ Set.range W)
  have : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range V).union (Set.finite_range W))
  let V' : ι → S := fun i => ⟨V i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  let W' : ι → S := fun i => ⟨W i, Submodule.subset_span (Or.inr ⟨i, rfl⟩)⟩
  have key :
      ∑ i, ∑ j, c i * c j *
          (⟪W i, W j⟫ * ⟪V i, V j⟫ - ⟪V i, W j⟫ * ⟪W i, V j⟫) =
        ⟪∑ i, c i • exteriorPower.ιMulti ℝ 2 ![V' i, W' i],
          ∑ j, c j • exteriorPower.ιMulti ℝ 2 ![V' j, W' j]⟫ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right,
      exteriorPower.inner_ιMulti_ιMulti, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_inner,
      V', W']
    ring
  rw [key]
  exact real_inner_self_nonneg

end DifferentialGeometry.Analysis.InnerProductSpace
