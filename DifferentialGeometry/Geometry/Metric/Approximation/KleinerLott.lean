module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.MetricGeometry

universe u

theorem kleinerLottApprox_punit_of_diam_le {N : Type u} [mN : MetricSpace N] (n : N)
    (hb : Bornology.IsBounded (univ : Set N)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (R : ℝ)
    (hR : 0 < R) (hRε : Metric.diam (univ : Set N) ≤ ε * R) :
    Nonempty (@KleinerLottApprox N PUnit.{1} (mN.rescale R⁻¹ (inv_pos.mpr hR)) _
      n PUnit.unit ε) := by
  refine ⟨@KleinerLottApprox.mk N PUnit.{1} (mN.rescale R⁻¹ (inv_pos.mpr hR)) _ n PUnit.unit ε
    hε hε1 (fun _ => PUnit.unit) rfl ?_ ?_⟩
  · intro x _ x' _
    rw [dist_self, zero_sub, abs_neg, MetricSpace.rescale_dist,
      abs_of_nonneg (mul_nonneg (inv_pos.mpr hR).le dist_nonneg)]
    have hd : dist x x' ≤ Metric.diam (univ : Set N) :=
      Metric.dist_le_diam_of_mem hb (mem_univ x) (mem_univ x')
    rw [inv_mul_le_iff₀ hR]
    linarith
  · intro y _
    have hmem : y ∈ (fun _ : N => PUnit.unit) ''
        @Metric.ball N (mN.rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace n ε⁻¹ :=
      ⟨n, @Metric.mem_ball_self N (mN.rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace _ _
        (inv_pos.mpr hε), Subsingleton.elim _ _⟩
    rw [Metric.infDist_zero_of_mem hmem]
    exact hε.le

end DifferentialGeometry.MetricGeometry
