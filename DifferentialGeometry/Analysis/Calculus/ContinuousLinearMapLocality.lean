module

public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem continuousLinearMap_eq_zero_of_eqOn_of_mem_nhds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : E →L[ℝ] F} {U : Set E} {z : E} {c : F} (hU : U ∈ 𝓝 z) (h : ∀ w ∈ U, D w = c) :
    c = 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hz : D z = c := h z (hball (by rw [Metric.mem_ball, dist_self]; exact hδ))
  have hw : ∀ w : E, D w = 0 := by
    intro w
    have hpos : 0 < δ / (2 * (‖w‖ + 1)) := by positivity
    have hsmall : δ / (2 * (‖w‖ + 1)) * ‖w‖ < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    have hmem : z + (δ / (2 * (‖w‖ + 1))) • w ∈ U :=
      hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hpos]
        exact hsmall)
    have h1 : D z + (δ / (2 * (‖w‖ + 1))) • D w = D z := by
      rw [← map_smul, ← map_add, h (z + _ • w) hmem, hz]
    have h2 : (δ / (2 * (‖w‖ + 1))) • D w = 0 :=
      add_left_cancel (show D z + (δ / (2 * (‖w‖ + 1))) • D w = D z + 0 by rw [add_zero]; exact h1)
    exact (smul_eq_zero.mp h2).resolve_left (ne_of_gt hpos)
  rw [← hz, hw z]

end DifferentialGeometry.Analysis.Calculus
