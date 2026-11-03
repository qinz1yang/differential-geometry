module

public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

theorem continuousOn_tsum_weighted_sq_of_coeff_of_summable_weight_ratio
    {ι T : Type*} [TopologicalSpace T] {w w' : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    (hsum : Summable fun i => w i / w' i)
    {x : T → ι → ℝ} {s : Set T}
    (hcoord : ∀ i, ContinuousOn (fun t => x t i) s)
    (hx : ∀ t ∈ s, Summable fun i => w i * (x t i) ^ 2)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ s, Summable (fun i => w' i * (x t i) ^ 2) ∧
      (∑' i, w' i * (x t i) ^ 2) ≤ C ^ 2) :
    ContinuousOn (fun t => ∑' i, w i * (x t i) ^ 2) s := by
  classical
  have hx_sum : ∀ t ∈ s, Summable fun i => w i * (x t i) ^ 2 := hx
  have hC_nonneg : 0 ≤ C := hC
  have hterm : ∀ i, ContinuousOn (fun t => w i * (x t i) ^ 2) s := by
    intro i
    exact continuousOn_const.mul ((hcoord i).pow 2)
  have hmajor : Summable (fun i => C ^ 2 * (w i / w' i)) :=
    hsum.mul_left (C ^ 2)
  have hle : ∀ i t, t ∈ s → w i * (x t i) ^ 2 ≤ C ^ 2 * (w i / w' i) := by
    intro i t ht
    have hw'pos : 0 < w' i := hw' i
    have hw'le : w' i * (x t i) ^ 2 ≤ C ^ 2 := by
      exact (Summable.le_tsum (hbound t ht).1 i
        (fun j _ => mul_nonneg (le_of_lt (hw' j)) (sq_nonneg _))).trans (hbound t ht).2
    have hratio : 0 ≤ w i / w' i := div_nonneg (le_of_lt (hw i)) (le_of_lt hw'pos)
    calc
      w i * (x t i) ^ 2 = (w i / w' i) * (w' i * (x t i) ^ 2) := by
        field_simp [ne_of_gt hw'pos]
      _ ≤ (w i / w' i) * C ^ 2 := mul_le_mul_of_nonneg_left hw'le hratio
      _ = C ^ 2 * (w i / w' i) := by ring
  refine continuousOn_tsum hterm hmajor ?_
  intro i t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (hw i)) (sq_nonneg _))]
  exact hle i t ht

end Spectral
end Analysis
end DifferentialGeometry
