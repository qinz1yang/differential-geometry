module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section

namespace DifferentialGeometry.Analysis

open scoped RealInnerProductSpace

theorem norm_sq_finite_eigenCombination {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    (s : Finset ι) (c : ι → ℝ) :
    ‖∑ i ∈ s, c i • b i‖ ^ 2 = ∑ i ∈ s, (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rw [b.orthonormal.inner_sum c c s]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [sq]

theorem HilbertBasis.inner_finite_sum {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [DecidableEq ι] (b : HilbertBasis ι ℝ H)
    (s : Finset ι) (c : ι → ℝ) (j : ι) :
    inner ℝ (b j) (∑ i ∈ s, c i • b i) = if j ∈ s then c j else 0 := by
  classical
  by_cases hj : j ∈ s
  · simp only [hj, ite_true]
    exact b.orthonormal.inner_right_sum c hj
  · simp only [hj, ite_false]
    rw [inner_sum]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j i]
    rw [ite_eq_right]
    · simp
    · exact fun h => hj (h ▸ hi)

theorem HilbertBasis.tsum_sq_inner_eq_norm_sq {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H) (u : H) :
    ∑' i, (inner ℝ (b i) u) ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner u u]
  refine tsum_congr (fun i => ?_)
  rw [real_inner_comm (b i) u]
  ring

theorem norm_sq_finite_weighted_eigenCombination {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    (s : Finset ι) (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ‖∑ i ∈ s, (Real.sqrt (w i) * c i) • b i‖ ^ 2 =
      ∑ i ∈ s, w i * (c i) ^ 2 := by
  rw [norm_sq_finite_eigenCombination]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_pow, Real.sq_sqrt (hw i)]

end DifferentialGeometry.Analysis
