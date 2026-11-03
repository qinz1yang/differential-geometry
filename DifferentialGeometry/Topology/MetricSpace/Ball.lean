module

public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

set_option autoImplicit false

open Set

namespace Metric

theorem ofReal_sub_le_edist_of_mem_closedEBall_of_mem_frontier
    {X : Type*} [PseudoEMetricSpace X] {p y z : X} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R)
    (hy : y ∈ closedEBall p (ENNReal.ofReal r))
    (hz : z ∈ frontier (closedEBall p (ENNReal.ofReal R))) :
    ENNReal.ofReal (R - r) ≤ edist z y := by
  have hR : 0 ≤ R := hr.trans hrR
  have hzR : edist z p = ENNReal.ofReal R := by
    have h := frontier_le_subset_eq
      (f := fun y : X => edist y p) (g := fun _ => ENNReal.ofReal R)
      (by fun_prop) continuous_const hz
    simpa only [mem_ofPred_eq] using h
  have hsum : ENNReal.ofReal (R - r) + ENNReal.ofReal r ≤
      edist z y + ENNReal.ofReal r := by
    calc
      ENNReal.ofReal (R - r) + ENNReal.ofReal r = ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hrR) hr, sub_add_cancel]
      _ = edist z p := hzR.symm
      _ ≤ edist z y + edist y p := edist_triangle z y p
      _ ≤ edist z y + ENNReal.ofReal r := by
        simpa only [add_comm] using add_le_add_right hy (edist z y)
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum

theorem sub_le_dist_of_mem_closedBall_of_mem_frontier
    {X : Type*} [MetricSpace X] {p y z : X} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R)
    (hy : y ∈ closedBall p r)
    (hz : z ∈ frontier (closedBall p R)) :
    R - r ≤ dist z y := by
  have hR : 0 ≤ R := hr.trans hrR
  have hy' : y ∈ closedEBall p (ENNReal.ofReal r) := by
    rwa [Metric.closedEBall_ofReal hr]
  have hz' : z ∈ frontier (closedEBall p (ENNReal.ofReal R)) := by
    rwa [Metric.closedEBall_ofReal hR]
  have h := ofReal_sub_le_edist_of_mem_closedEBall_of_mem_frontier hr hrR hy' hz'
  have hdist : ENNReal.ofReal (R - r) ≤ ENNReal.ofReal (dist z y) := by
    simpa only [edist_dist] using h
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hdist

end Metric
