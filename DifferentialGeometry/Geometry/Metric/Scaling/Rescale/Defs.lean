module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace MetricSpace

variable {X : Type*}

@[instance_reducible]
def rescale (m : MetricSpace X) (c : ℝ) (hc : 0 < c) : MetricSpace X := by
  letI : MetricSpace X := m
  apply MetricSpace.ofDistTopology (fun x y => c * dist x y)
  · intro x
    simp
  · intro x y
    rw [dist_comm]
  · intro x y z
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (dist_triangle x y z) hc.le
  · intro s
    rw [Metric.isOpen_iff]
    constructor
    · intro h x hx
      obtain ⟨ε, hε, hball⟩ := h x hx
      refine ⟨c * ε, mul_pos hc hε, fun y hy => hball ?_⟩
      rw [Metric.mem_ball, dist_comm]
      exact (mul_lt_mul_iff_right₀ hc).mp hy
    · intro h x hx
      obtain ⟨ε, hε, hball⟩ := h x hx
      refine ⟨ε / c, div_pos hε hc, fun y hy => hball y ?_⟩
      rw [Metric.mem_ball, dist_comm] at hy
      nlinarith [(lt_div_iff₀ hc).mp hy]
  · intro x y h
    exact eq_of_dist_eq_zero ((mul_eq_zero.mp h).resolve_left hc.ne')

def rescaleHomeomorph (m : MetricSpace X) (c : ℝ) (hc : 0 < c) :
    @Homeomorph X X m.toUniformSpace.toTopologicalSpace
      (m.rescale c hc).toUniformSpace.toTopologicalSpace :=
  @Homeomorph.refl X m.toUniformSpace.toTopologicalSpace

end MetricSpace
