module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRankRigidity
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureReactionAlgebra

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

theorem posSemidef_rank_two_kernel_not_annihilated :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.PosSemidef ∧ A.rank = 2 ∧
      ¬ (∀ v : Fin 3 → ℝ, Matrix.mulVec A v = 0 →
        Matrix.mulVec (curvatureOperatorReaction3 A) v = 0) := by
  refine ⟨Matrix.diagonal ![0, 1, 1], ?_, ?_, ?_⟩
  · refine Matrix.PosSemidef.diagonal fun i => ?_
    fin_cases i <;> norm_num
  · have hf : (Finset.univ.filter
        (fun i : Fin 3 => (![0, 1, 1] : Fin 3 → ℝ) i ≠ 0)) = {1, 2} := by
      ext i
      fin_cases i <;> simp
    rw [Matrix.rank_diagonal, Fintype.card_subtype, hf]
    decide
  · intro hann
    have hA : (Matrix.diagonal ![0, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> norm_num
    have hrank : (Matrix.diagonal ![0, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ).rank = 2 := by
      have hf : (Finset.univ.filter
          (fun i : Fin 3 => (![0, 1, 1] : Fin 3 → ℝ) i ≠ 0)) = {1, 2} := by
        ext i
        fin_cases i <;> simp
      rw [Matrix.rank_diagonal, Fintype.card_subtype, hf]
      decide
    exact curvatureOperator_rank_two_reaction_annihilation_impossible hA hrank hann

theorem exists_posSemidef_rank_zero_kernel_annihilated :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.PosSemidef ∧ A.rank = 0 ∧
      (∀ v : Fin 3 → ℝ, Matrix.mulVec A v = 0 →
        Matrix.mulVec (curvatureOperatorReaction3 A) v = 0) := by
  refine ⟨0, Matrix.PosSemidef.zero, Matrix.rank_zero, ?_⟩
  intro v _
  simp [curvatureOperatorReaction3]

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end
