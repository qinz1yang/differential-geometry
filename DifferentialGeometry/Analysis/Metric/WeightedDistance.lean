module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Metric

theorem mul_dist_sq_lower_of_le_on_ball {M : Type*} [PseudoMetricSpace M]
    {w : M → ℝ} {lam c δ : ℝ} {x y q : M}
    (hlam : 0 < lam) (hδ : 0 ≤ 1 - δ)
    (hw : (1 - δ) * lam ≤ w y)
    (hquant : c ^ 2 ≤ lam * dist q x ^ 2)
    (hy : y ∈ Metric.closedBall x (c / (2 * Real.sqrt lam))) :
    (1 - δ) * c ^ 2 / 4 ≤ w y * dist q y ^ 2 := by
  have hsqrt : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hc : 0 ≤ c := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hsqrt)).mp
      (Metric.mem_closedBall.mp hy)
    have h0 : 0 ≤ dist y x * (2 * Real.sqrt lam) :=
      mul_nonneg dist_nonneg (by positivity)
    linarith only [h, h0]
  have hroot : c ≤ Real.sqrt lam * dist q x := by
    apply (sq_le_sq₀ hc (mul_nonneg hsqrt.le dist_nonneg)).mp
    rw [mul_pow, Real.sq_sqrt hlam.le]
    exact hquant
  have hnear : dist y x ≤ dist q x / 2 := by
    apply (Metric.mem_closedBall.mp hy).trans
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hsqrt)).mpr
    linarith only [hroot]
  have htriangle := dist_triangle q y x
  have hdist : dist q x / 2 ≤ dist q y := by linarith only [htriangle, hnear]
  have hfactor : 0 ≤ w y := (mul_nonneg hδ hlam.le).trans hw
  calc
    (1 - δ) * c ^ 2 / 4 ≤
        ((1 - δ) * lam) * (dist q x / 2) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hquant hδ]
    _ ≤ w y * dist q y ^ 2 :=
      mul_le_mul hw (pow_le_pow_left₀ (div_nonneg dist_nonneg (by norm_num)) hdist 2)
        (sq_nonneg _) hfactor

end DifferentialGeometry.Analysis.Metric
