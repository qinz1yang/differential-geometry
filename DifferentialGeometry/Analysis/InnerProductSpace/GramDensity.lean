module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis

theorem gramDet_orthogonal_decomposition {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype ι] [DecidableEq ι]
    (v0 : F) (v : ι → F) (hperp : ∀ i, inner ℝ v0 (v i) = 0) :
    (Matrix.gram ℝ (fun o : Option ι => o.elim v0 v)).det =
      ‖v0‖ ^ 2 * (Matrix.gram ℝ v).det := by
  let e : Option ι ≃ ι ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit ι
  let T := Matrix.gram ℝ v
  let D : Matrix PUnit.{1} PUnit.{1} ℝ := Matrix.of fun _ _ => inner ℝ v0 v0
  have hblock : Matrix.reindex e e (Matrix.gram ℝ (fun o : Option ι => o.elim v0 v)) =
      Matrix.fromBlocks T 0 0 D := by
    ext a b
    rcases a with i | a
    · rcases b with j | b
      · rfl
      · cases b
        change inner ℝ (v i) v0 = 0
        rw [real_inner_comm]
        exact hperp i
    · cases a
      rcases b with j | b
      · exact hperp j
      · cases b
        rfl
  have hdet : (Matrix.gram ℝ (fun o : Option ι => o.elim v0 v)).det =
      (Matrix.gram ℝ v).det * inner ℝ v0 v0 := by
    rw [← Matrix.det_reindex_self e, hblock, Matrix.det_fromBlocks_zero₂₁]
    rw [Matrix.det_unique D]
    rfl
  rw [hdet, real_inner_self_eq_norm_sq]
  ring

theorem gramDensity_orthogonal_decomposition {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype ι] [DecidableEq ι]
    (v0 : F) (v : ι → F) (hperp : ∀ i, inner ℝ v0 (v i) = 0) :
    Real.sqrt (Matrix.det (Matrix.gram ℝ (fun o : Option ι => o.elim v0 v))) =
      ‖v0‖ * Real.sqrt (Matrix.det (Matrix.gram ℝ v)) := by
  rw [gramDet_orthogonal_decomposition v0 v hperp, Real.sqrt_mul (sq_nonneg ‖v0‖),
    Real.sqrt_sq (norm_nonneg v0)]

end DifferentialGeometry.Analysis
