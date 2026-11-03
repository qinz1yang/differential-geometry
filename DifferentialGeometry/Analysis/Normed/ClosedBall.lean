module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis

noncomputable def closedBallClamp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : Metric.closedBall (0 : E) 1 :=
  ⟨(max ‖x‖ 1)⁻¹ • x, by
    have hpos : 0 < max ‖x‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right ‖x‖ 1)
    have hle : ‖x‖ ≤ max ‖x‖ 1 := le_max_left ‖x‖ 1
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one hpos).mpr hle⟩

theorem continuous_closedBallClamp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (closedBallClamp E) := by
  have hf : Continuous (fun x : E => (max ‖x‖ 1)⁻¹) := by
    refine Continuous.inv₀ ?_ (fun x => ?_)
    · exact continuous_norm.max continuous_const
    · exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right ‖x‖ 1))
  refine Continuous.subtype_mk ?_ (fun x => (closedBallClamp E x).2)
  change Continuous (fun x : E => (max ‖x‖ 1)⁻¹ • x)
  exact hf.smul continuous_id

end DifferentialGeometry.Analysis
