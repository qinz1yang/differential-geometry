module

public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain
universe u

def activation (n : ℕ) : ℝ := (5 / 6 : ℝ) * 3 ^ n

theorem activation_pos (n : ℕ) : 0 < activation n :=
  mul_pos (by norm_num) (pow_pos (by norm_num) n)

theorem activation_succ (n : ℕ) : activation (n + 1) = 3 * activation n := by
  simp only [activation, pow_succ]
  ring

theorem activation_strictMono : StrictMono activation := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [activation_succ]
  linarith [activation_pos n]

end DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain
