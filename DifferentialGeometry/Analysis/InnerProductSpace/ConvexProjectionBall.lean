module

public import Mathlib.Analysis.Normed.Module.Convex
public import DifferentialGeometry.Geometry.Metric.ConvexProjection

@[expose] public section

noncomputable section

open Set Metric

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem norm_convexProjection_closedBall_eq_one {x : E} (hx : 1 ≤ ‖x‖) :
    ‖(DifferentialGeometry.Geometry.convexProjection ⟨0, by simp⟩
      isClosed_closedBall.isComplete (convex_closedBall (0 : E) 1) x : E)‖ = 1 := by
  let p : E := DifferentialGeometry.Geometry.convexProjection ⟨0, by simp⟩
    isClosed_closedBall.isComplete (convex_closedBall (0 : E) 1) x
  have hpball : p ∈ closedBall (0 : E) 1 :=
    (DifferentialGeometry.Geometry.convexProjection ⟨0, by simp⟩
      isClosed_closedBall.isComplete (convex_closedBall (0 : E) 1) x).property
  have hp : ‖p‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hpball
  apply le_antisymm hp
  by_contra hn
  have hplt : ‖p‖ < 1 := lt_of_not_ge hn
  have hne : x - p ≠ 0 := by
    intro hzero
    have hxp : x = p := sub_eq_zero.mp hzero
    rw [hxp] at hx
    exact (not_lt_of_ge hx) hplt
  let t : ℝ := (1 - ‖p‖) / (2 * (‖x - p‖ + 1))
  have hden : 0 < 2 * (‖x - p‖ + 1) := by positivity
  have ht : 0 < t := div_pos (sub_pos.mpr hplt) hden
  have htnorm : ‖p‖ + t * ‖x - p‖ < 1 := by
    have hmul : t * (2 * (‖x - p‖ + 1)) = 1 - ‖p‖ :=
      div_mul_cancel₀ _ (ne_of_gt hden)
    nlinarith [norm_nonneg (x - p)]
  have hy : p + t • (x - p) ∈ closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖p + t • (x - p)‖ ≤ ‖p‖ + ‖t • (x - p)‖ := norm_add_le _ _
      _ = ‖p‖ + t * ‖x - p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ ≤ 1 := htnorm.le
  have hvar := DifferentialGeometry.Geometry.convexProjection_variational
    ⟨0, by simp⟩ isClosed_closedBall.isComplete (convex_closedBall (0 : E) 1)
    x ⟨p + t • (x - p), hy⟩
  change inner ℝ (x - p) (p + t • (x - p) - p) ≤ 0 at hvar
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, mul_comm] at hvar
  exact (not_le_of_gt (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) ht)) hvar

end DifferentialGeometry.Analysis.InnerProductSpace

end
