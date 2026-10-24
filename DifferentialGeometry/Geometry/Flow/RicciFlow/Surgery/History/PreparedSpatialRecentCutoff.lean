import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStatePort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff

set_option autoImplicit false
noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Surgery.Topology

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
