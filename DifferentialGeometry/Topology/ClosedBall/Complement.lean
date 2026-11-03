module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

set_option autoImplicit false

open Set Function Metric
open scoped Topology

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isPathConnected_ball_sdiff_closedBall (hdim : 1 < Module.rank ℝ E)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    IsPathConnected (Metric.ball (0 : E) R \ Metric.closedBall (0 : E) r) := by
  have hs : IsPathConnected (Metric.sphere (0 : E) 1) :=
    isPathConnected_sphere hdim (0 : E) zero_le_one
  have hi : IsPathConnected (Ioo r R) :=
    (convex_Ioo r R).isPathConnected ⟨(r + R) / 2, by constructor <;> linarith⟩
  have heq : (fun p : E × ℝ => p.2 • p.1) ''
      (Metric.sphere (0 : E) 1 ×ˢ Ioo r R) = Metric.ball (0 : E) R \ Metric.closedBall (0 : E) r := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      have hz' : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
      have ht0 : 0 < t := hr.trans_lt ht.1
      rw [mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
        norm_smul, Real.norm_of_nonneg ht0.le, hz', mul_one, not_le]
      exact ⟨ht.2, ht.1⟩
    · intro hx
      have hxR : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx.1
      have hxr : r < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx.2
      have hxpos := hr.trans_lt hxr
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hxr, hxR⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
      · change ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
  rw [← heq]
  exact (hs.prod hi).image (f := fun p : E × ℝ => p.2 • p.1)
    (continuous_snd.smul continuous_fst)

end DifferentialGeometry.Topology
