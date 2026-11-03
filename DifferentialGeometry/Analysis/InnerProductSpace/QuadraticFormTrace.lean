module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace OrthonormalBasis

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

theorem sum_bilinear_diag_comp (e : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] F) :
    (∑ i, B (T (e i)) (T (e i))) =
      ∑ i, ∑ j, (inner ℝ (e i) ((T.comp T.adjoint) (e j))) • B (e i) (e j) := by
  classical
  have h_expand (k : ι) : B (T (e k)) (T (e k)) =
      ∑ i, ∑ j, (inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k))) • B (e i) (e j) := by
    conv_lhs => rw [← e.sum_repr' (T (e k))]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h_coeff (i j : ι) :
      (∑ k, inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k))) =
        inner ℝ (e i) ((T.comp T.adjoint) (e j)) := by
    calc
      (∑ k, inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k))) =
          ∑ k, inner ℝ (T.adjoint (e i)) (e k) * inner ℝ (e k) (T.adjoint (e j)) := by
        apply Finset.sum_congr rfl
        intro k hk
        calc
          inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k)) =
              inner ℝ (T.adjoint (e i)) (e k) * inner ℝ (e j) (T (e k)) := by
            exact congrArg (fun z => z * inner ℝ (e j) (T (e k)))
              (ContinuousLinearMap.adjoint_inner_left T (e k) (e i)).symm
          _ = inner ℝ (T.adjoint (e i)) (e k) *
                inner ℝ (e k) (T.adjoint (e j)) := by
            refine congrArg (fun z => inner ℝ (T.adjoint (e i)) (e k) * z) ?_
            exact (real_inner_comm (T (e k)) (e j)).trans
              (ContinuousLinearMap.adjoint_inner_right T (e k) (e j)).symm
      _ = inner ℝ (T.adjoint (e i)) (T.adjoint (e j)) := e.sum_inner_mul_inner _ _
      _ = inner ℝ (e i) ((T.comp T.adjoint) (e j)) :=
        ContinuousLinearMap.adjoint_inner_left T (T.adjoint (e j)) (e i)
  calc
    (∑ k, B (T (e k)) (T (e k))) =
        ∑ k, ∑ i, ∑ j,
          (inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k))) • B (e i) (e j) :=
      Finset.sum_congr rfl fun k hk => h_expand k
    _ = ∑ i, ∑ j,
        (∑ k, inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k))) • B (e i) (e j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_smul]
    _ = ∑ i, ∑ j, (inner ℝ (e i) ((T.comp T.adjoint) (e j))) • B (e i) (e j) := by
      simp only [h_coeff]

end OrthonormalBasis

end
