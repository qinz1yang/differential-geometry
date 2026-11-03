module

public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_tsum_weighted_sq_of_coeff_of_summable_bound {ι α : Type*} {l : Filter α}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {f : α → ι → ℝ} {v : ι → ℝ}
    (hcoeff : ∀ i, Tendsto (fun x => f x i) l (𝓝 (v i)))
    {B : ι → ℝ} (hB : Summable B)
    (hbound : ∀ᶠ x in l, ∀ i, w i * (f x i) ^ 2 ≤ B i)
    (hv : Summable (fun i => w i * (v i) ^ 2)) :
    Tendsto (fun x => ∑' i, w i * (f x i - v i) ^ 2) l (𝓝 0) := by
  have hsum : Summable (fun i => 2 * B i + 2 * (w i * (v i) ^ 2)) :=
    (hB.mul_left 2).add (hv.mul_left 2)
  have hlim : Tendsto
      (fun x => ∑' i, w i * (f x i - v i) ^ 2) l (𝓝 (0 : ℝ)) := by
    have hlim := tendsto_tsum_of_dominated_convergence hsum
      (fun i => ((hcoeff i).sub_const (v i)).pow 2 |>.const_mul (w i))
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, tsum_zero] at hlim
    apply hlim
    filter_upwards [hbound] with x hx i
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw i) (sq_nonneg _))]
    have hsq : (f x i - v i) ^ 2 ≤ 2 * (f x i) ^ 2 + 2 * (v i) ^ 2 := by
      nlinarith [sq_nonneg (f x i + v i)]
    nlinarith [mul_le_mul_of_nonneg_left hsq (hw i), hx i]
  exact hlim

end DifferentialGeometry.Analysis
