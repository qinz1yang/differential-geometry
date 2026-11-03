module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric

open Set

theorem lt_infEDist_of_le_infEDist_of_edist_lt {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} {z v : X} {c δ : ℝ} (hδ0 : 0 < δ) (hδc : δ < c)
    (hz : ENNReal.ofReal c ≤ Metric.infEDist z A)
    (hv : edist v z < ENNReal.ofReal δ) :
    ENNReal.ofReal (c - δ) < Metric.infEDist v A := by
  rw [ENNReal.ofReal_sub c hδ0.le]
  by_cases htop : Metric.infEDist v A = ⊤
  · rw [htop]
    exact ENNReal.ofReal_lt_top
  · refine ENNReal.sub_lt_of_lt_add (ENNReal.ofReal_le_ofReal hδc.le) ?_
    have htri : Metric.infEDist z A ≤ Metric.infEDist v A + edist z v :=
      Metric.infEDist_le_infEDist_add_edist
    have hzv : edist z v < ENNReal.ofReal δ := by
      simpa only [edist_comm] using hv
    exact hz.trans_lt (htri.trans_lt (ENNReal.add_lt_add_left htop hzv))

end DifferentialGeometry.Geometry.Metric
