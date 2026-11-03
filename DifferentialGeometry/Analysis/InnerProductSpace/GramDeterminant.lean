module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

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
