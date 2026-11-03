module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

theorem tsum_abs_inner_mul_le_sqrt_mul_norm
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : Summable (fun i => (w i) ^ 2)) (x : H) :
    (∑' i, (|(⟪b i, x⟫_ℝ)| * w i)) ≤ Real.sqrt (∑' i, (w i) ^ 2) * ‖x‖ := by
  have hc_summ : Summable (fun i => (⟪b i, x⟫_ℝ) ^ 2) := by
    have h := b.summable_inner_mul_inner x x
    simpa [real_inner_comm, sq, real_inner_self_eq_norm_sq] using h
  have hparse : ∑' i, (⟪b i, x⟫_ℝ) ^ 2 = ‖x‖ ^ 2 := by
    have h := b.tsum_inner_mul_inner x x
    simpa [real_inner_comm, sq, real_inner_self_eq_norm_sq] using h
  refine Real.tsum_le_of_sum_le (fun i => ?_) (fun s => ?_)
  · exact mul_nonneg (abs_nonneg _) (hw i)
  · have hcs : (∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i)) ^ 2 ≤
        (∑ i ∈ s, |(⟪b i, x⟫_ℝ)| ^ 2) * ∑ i ∈ s, (w i) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |(⟪b i, x⟫_ℝ)|) w
    have hcs' : (∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i)) ^ 2 ≤
        (∑' i, (⟪b i, x⟫_ℝ) ^ 2) * ∑' i, (w i) ^ 2 := by
      refine hcs.trans ?_
      have h1 : ∑ i ∈ s, |(⟪b i, x⟫_ℝ)| ^ 2 ≤ ∑' i, (⟪b i, x⟫_ℝ) ^ 2 := by
        have hle := hc_summ.sum_le_tsum s (fun i _ => sq_nonneg (⟪b i, x⟫_ℝ))
        simpa only [sq_abs] using hle
      have h2 : ∑ i ∈ s, (w i) ^ 2 ≤ ∑' i, (w i) ^ 2 :=
        hsum.sum_le_tsum s (fun i _ => sq_nonneg (w i))
      exact mul_le_mul h1 h2 (Finset.sum_nonneg (fun i _ => sq_nonneg (w i)))
        (tsum_nonneg (fun i => sq_nonneg (⟪b i, x⟫_ℝ)))
    have hnn : 0 ≤ ∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hw i))
    have hsqrt : ∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i) ≤
        Real.sqrt ((∑' i, (⟪b i, x⟫_ℝ) ^ 2) * ∑' i, (w i) ^ 2) := by
      calc
        ∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i) =
            Real.sqrt ((∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i)) ^ 2) :=
          (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt ((∑' i, (⟪b i, x⟫_ℝ) ^ 2) * ∑' i, (w i) ^ 2) :=
          Real.sqrt_le_sqrt hcs'
    calc
      ∑ i ∈ s, (|(⟪b i, x⟫_ℝ)| * w i)
          ≤ Real.sqrt ((∑' i, (⟪b i, x⟫_ℝ) ^ 2) * ∑' i, (w i) ^ 2) := hsqrt
      _ = Real.sqrt (∑' i, (w i) ^ 2) * ‖x‖ := by
        rw [Real.sqrt_mul (tsum_nonneg (fun i => sq_nonneg (⟪b i, x⟫_ℝ))),
          hparse, Real.sqrt_sq (norm_nonneg x)]
        ring

end Spectral
end Analysis
end DifferentialGeometry

end
