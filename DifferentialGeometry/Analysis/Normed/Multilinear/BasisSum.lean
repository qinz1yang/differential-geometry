module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ContinuousMultilinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

theorem sum_basis_apply_sq_le_card_pow_mul_opNorm_sq
    (b : OrthonormalBasis ι ℝ E) (j : ℕ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ) :
    (∑ i : Fin j → ι, ‖A (fun k => b (i k))‖ ^ 2) ≤
      ((Fintype.card ι : ℝ) ^ j) * ‖A‖ ^ 2 := by
  classical
  have hterm : ∀ i : Fin j → ι,
      ‖A (fun k => b (i k))‖ ≤ ‖A‖ := by
    intro i
    refine (A.le_opNorm (fun k => b (i k))).trans ?_
    have hprod : (∏ k : Fin j, ‖b (i k)‖) = 1 := by
      refine Finset.prod_eq_one ?_
      intro k _
      exact b.orthonormal.norm_eq_one (i k)
    rw [hprod, mul_one]
  have hsum :
      (∑ i : Fin j → ι, ‖A (fun k => b (i k))‖ ^ 2) ≤
        ∑ _ : Fin j → ι, ‖A‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hterm i) 2
  have hcard : (Finset.univ : Finset (Fin j → ι)).card =
      (Fintype.card ι) ^ j := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  calc
    (∑ i : Fin j → ι, ‖A (fun k => b (i k))‖ ^ 2)
        ≤ ∑ _ : Fin j → ι, ‖A‖ ^ 2 := hsum
    _ = ((Finset.univ : Finset (Fin j → ι)).card : ℝ) * ‖A‖ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Fintype.card ι : ℝ) ^ j) * ‖A‖ ^ 2 := by
      rw [hcard]
      push_cast
      ring

end ContinuousMultilinearMap

end
