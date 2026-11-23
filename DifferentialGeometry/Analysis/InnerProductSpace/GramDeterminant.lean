module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower

@[expose] public section

section WedgeGramPositivityBody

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

end WedgeGramPositivityBody

open scoped InnerProductSpace

namespace Matrix

theorem det_gram_option_of_orthogonal
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {w : ι → E} (h : ∀ i, inner ℝ v (w i) = 0) :
    (Matrix.gram ℝ (fun o : Option ι => Option.elim o v w)).det =
      ‖v‖ ^ 2 * (Matrix.gram ℝ w).det := by
  classical
  let e : Option ι ≃ ι ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit ι
  let T : Matrix ι ι ℝ := Matrix.gram ℝ w
  let D : Matrix PUnit.{1} PUnit.{1} ℝ := Matrix.of fun _ _ => ‖v‖ ^ 2
  have hblock : Matrix.reindex e e (Matrix.gram ℝ (fun o : Option ι => Option.elim o v w)) =
      Matrix.fromBlocks T 0 0 D := by
    ext a b
    rcases a with i | a
    · rcases b with j | b
      · rfl
      · cases b
        change inner ℝ (w i) v = 0
        rw [real_inner_comm]
        exact h i
    · cases a
      rcases b with j | b
      · change inner ℝ v (w j) = 0
        exact h j
      · cases b
        change inner ℝ v v = ‖v‖ ^ 2
        exact real_inner_self_eq_norm_sq v
  rw [← Matrix.det_reindex_self e, hblock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_unique D]
  simp [D, T, mul_comm]

end Matrix

namespace DifferentialGeometry.Analysis

theorem norm_orthogonalComponent_mul_norm_eq_sqrt_gram
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w : V} (hv : v ≠ 0) :
    ‖w - ((‖v‖ ^ 2)⁻¹ * ⟪w, v⟫_ℝ) • v‖ * ‖v‖ =
      Real.sqrt (‖w‖ ^ 2 * ‖v‖ ^ 2 - ⟪w, v⟫_ℝ ^ 2) := by
  classical
  let c : ℝ := (‖v‖ ^ 2)⁻¹ * ⟪w, v⟫_ℝ
  let u : V := w - c • v
  have hnormv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnormvsq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnormv
  have hcv : c * ‖v‖ ^ 2 = ⟪w, v⟫_ℝ := by
    simp only [c]
    field_simp [hnormvsq]
  have hcalc : ‖u‖ ^ 2 * ‖v‖ ^ 2 = ‖w‖ ^ 2 * ‖v‖ ^ 2 - ⟪w, v⟫_ℝ ^ 2 := by
    have hnorm : ‖u‖ ^ 2 = ‖w‖ ^ 2 - 2 * c * ⟪w, v⟫_ℝ + c ^ 2 * ‖v‖ ^ 2 := by
      simp only [u, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs]
      rw [mul_pow, sq_abs]
      ring
    have hc' : c = ⟪w, v⟫_ℝ / ‖v‖ ^ 2 := by
      simp only [c]
      field_simp [hnormvsq]
    rw [hnorm, hc']
    field_simp [hnormvsq]
    ring
  have hnonneg : 0 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 - ⟪w, v⟫_ℝ ^ 2 := by
    rw [← hcalc]
    positivity
  calc
    ‖u‖ * ‖v‖ = Real.sqrt ((‖u‖ * ‖v‖) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
      positivity
    _ = Real.sqrt (‖u‖ ^ 2 * ‖v‖ ^ 2) := by rw [mul_pow]
    _ = Real.sqrt (‖w‖ ^ 2 * ‖v‖ ^ 2 - ⟪w, v⟫_ℝ ^ 2) := by rw [hcalc]

end DifferentialGeometry.Analysis
