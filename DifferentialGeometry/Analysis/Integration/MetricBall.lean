module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry

theorem measure_ball_lower_of_mem_ball {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {O x : X} {A r q c : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hx : edist x O < ENNReal.ofReal (A * r))
    (hqlow : (A + 1 / 100) * r ≤ q)
    (hqup : q ≤ (A + 1) * r)
    (hO : ENNReal.ofReal (c * (r / 100) ^ 3) ≤ μ (Metric.eball O (ENNReal.ofReal (r / 100)))) :
    ENNReal.ofReal (c / (100 * (A + 1)) ^ 3 * q ^ 3) ≤
      μ (Metric.eball x (ENNReal.ofReal q)) := by
  have hqpos : 0 < q := by
    have hcoef : 0 < A + 1 / 100 := by linarith
    exact lt_of_lt_of_le (mul_pos hcoef hr) hqlow
  have hden : 0 < 100 * (A + 1) := by linarith
  have hsub : Metric.eball O (ENNReal.ofReal (r / 100)) ⊆
      Metric.eball x (ENNReal.ofReal q) := by
    intro u hu
    rw [Metric.mem_eball] at hu ⊢
    calc
      edist u x ≤ edist u O + edist O x := edist_triangle u O x
      _ = edist u O + edist x O := by rw [edist_comm O x]
      _ < ENNReal.ofReal (r / 100) + ENNReal.ofReal (A * r) :=
        ENNReal.add_lt_add hu hx
      _ = ENNReal.ofReal ((A + 1 / 100) * r) := by
        rw [← ENNReal.ofReal_add (div_nonneg hr.le (by norm_num))
          (mul_nonneg hA.le hr.le)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hqlow
  by_cases hc : 0 ≤ c
  · have hq' : q / (100 * (A + 1)) ≤ r / 100 := by
      rw [div_le_iff₀ hden]
      nlinarith
    have hpow : (q / (100 * (A + 1))) ^ 3 ≤ (r / 100) ^ 3 :=
      pow_le_pow_left₀ (div_nonneg hqpos.le hden.le) hq' 3
    have hcoef : c / (100 * (A + 1)) ^ 3 * q ^ 3 ≤ c * (r / 100) ^ 3 := by
      rw [show c / (100 * (A + 1)) ^ 3 * q ^ 3 =
        c * (q / (100 * (A + 1))) ^ 3 by
        rw [div_pow]
        ring]
      exact mul_le_mul_of_nonneg_left hpow hc
    exact (ENNReal.ofReal_le_ofReal hcoef).trans (hO.trans (measure_mono hsub))
  · have hcneg : c < 0 := lt_of_not_ge hc
    have hleft : c / (100 * (A + 1)) ^ 3 * q ^ 3 < 0 := by
      have hdiv : c / (100 * (A + 1)) ^ 3 < 0 :=
        div_neg_of_neg_of_pos hcneg (pow_pos hden 3)
      exact mul_neg_of_neg_of_pos hdiv (pow_pos hqpos 3)
    rw [ENNReal.ofReal_eq_zero.mpr hleft.le]
    exact bot_le

end DifferentialGeometry

end
