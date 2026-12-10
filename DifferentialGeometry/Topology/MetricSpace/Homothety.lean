module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Basic

public section

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace DifferentialGeometry.Topology.MetricSpace

theorem mem_eball_map_iff_of_edist_mul
    {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    (e : α ≃ β) {c r : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (h : ∀ x y, edist (e x) (e y) = c * edist x y) {p x : α} :
    e x ∈ Metric.eball (e p) (c * r) ↔ x ∈ Metric.eball p r := by
  rw [Metric.mem_eball, Metric.mem_eball, h x p]
  exact ENNReal.mul_lt_mul_iff_right hc0 hctop

end DifferentialGeometry.Topology.MetricSpace
