import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStatePort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.ScaffoldData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordHistoryRestriction.BasicPort
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

def preparedSpatialHorizon : ℕ → ℝ
  | 0 => 0
  | n + 1 => (3 : ℝ) ^ n

theorem nat_lt_three_pow (n : ℕ) : (n : ℝ) < (3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith

namespace PreparedSpatialChain

open private overlapCastPoint overlapCastPoint_heq overlap_spatialWitness_transport from DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport
open DifferentialGeometry.RicciFlow.Surgery (metricScalarAt_eq_of_heq)

end PreparedSpatialChain
end DifferentialGeometry.RicciFlow.Surgery
