module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.Cauchy

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology ENNReal

namespace EMetric

theorem completeSpace_of_edist_lower {α : Type*} (d d' : PseudoEMetricSpace α)
    (htop : d.toUniformSpace.toTopologicalSpace =
      d'.toUniformSpace.toTopologicalSpace)
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ⊤)
    (hlower : ∀ x y, a * @edist α d.toEDist x y ≤ @edist α d'.toEDist x y)
    [@CompleteSpace α d.toUniformSpace] :
    @CompleteSpace α d'.toUniformSpace := by
  let : PseudoEMetricSpace α := d
  have hcomplete : @CompleteSpace α d.toUniformSpace := ‹_›
  let : CompleteSpace α := hcomplete
  let : PseudoEMetricSpace α := d'
  refine EMetric.complete_of_cauchySeq_tendsto (γ := α) fun u hu => ?_
  have huTarget : ∀ ε > 0, ∃ N, ∀ m, N ≤ m → ∀ n, N ≤ n →
      @edist α d'.toEDist (u m) (u n) < ε := by
    simpa only using (EMetric.cauchySeq_iff.mp hu)
  let : PseudoEMetricSpace α := d
  let : CompleteSpace α := hcomplete
  have huSource : CauchySeq u := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    have haε : 0 < a * ε := ENNReal.mul_pos ha0 (ne_of_gt hε)
    obtain ⟨N, hN⟩ := huTarget (a * ε) haε
    refine ⟨N, fun m hm n hn => ?_⟩
    change @edist α d.toEDist (u m) (u n) < ε
    exact (ENNReal.mul_lt_mul_iff_right ha0 hatop).mp
      ((hlower (u m) (u n)).trans_lt (hN m hm n hn))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete huSource
  refine ⟨x, ?_⟩
  rw [show @nhds α d'.toUniformSpace.toTopologicalSpace x =
      @nhds α d.toUniformSpace.toTopologicalSpace x by rw [htop]]
  exact hx

end EMetric

namespace Metric

theorem completeSpace_of_metric_lower {α : Type*} (d d' : MetricSpace α)
    (htop : d.toUniformSpace.toTopologicalSpace =
      d'.toUniformSpace.toTopologicalSpace)
    {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x y, c * @dist α d.toDist x y ≤ @dist α d'.toDist x y)
    [@CompleteSpace α d.toUniformSpace] :
    @CompleteSpace α d'.toUniformSpace := by
  have hc0 : ENNReal.ofReal c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hc)
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine EMetric.completeSpace_of_edist_lower d.toPseudoEMetricSpace
    d'.toPseudoEMetricSpace ?_ hc0 hctop ?_
  · simpa only using htop
  · intro x y
    rw [@edist_dist α d.toPseudoMetricSpace x y,
      @edist_dist α d'.toPseudoMetricSpace x y,
      ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (hlower x y)

end Metric
