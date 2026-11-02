import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedBridge
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutFamilyEventualDerivativeBounds
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem late_derivative_tests_of_flow_of_enhanced {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : LongTime.hasEnhancedAdmissibilityFull F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (L : LateCutFamily F K slices) : L.hasEventualDerivativeBounds := by
  have hadm' : hasAnalyticAdmissibility F δ := hasAnalyticAdmissibility_of_full hadm
  obtain ⟨E⟩ := hadm
  exact LongTime.lateCutFamily_hasEventualDerivativeBounds_of_canonicalNeckSupplies (F := F) (K := K) (hK := hK) (δ := δ) (hadm := hadm')
    (hdec := hdec) (slices := slices) (htimes := htimes) (hnonempty := hnonempty) (L := L)
    (Hp := E.toAnalyticSurgeryProfile)
    (hP1 := hasLinkedCanonicalWindows_of_linkedWindows _ E.linked_windows) (Ctime := E.Ctime)
    (hP2 := hasUniformScalarTimeDerivativeBound_of_supply _ _ E.time_derivative) (hP3 := allOrderCanonicalCollarWitnesses_of_collarWindowSupply _ E.collar_window)
    (hP4 := explicitConeToleranceBound_of_coneEpsilonSupply _ E.epsilon_cone) (hP6 := hasLateCanonicalNeighbourhoods_of_largerBallSupply _ E.larger_ball_canonical)
    (hP5 := lateLinkedRecords_of_supply _ E.late_linked_records)
    (hcompat := compatibleUpgradedCapRecords_of_supply _ E.compatible_cap_records)
    (hStrong := strongCanonicalWitnesses_of_supply _ E.strong) (hprof := modelConstraints_of_profile _ E.model_constraints)
    (heps := epsilonBound_of_coneEpsilonSupply _ E.epsilon_cone) (hRFCa := frontierCollarClause_of_fullSupply _ E.frontier_collar_full)
    (hCapWin := capWindowClause_of_profile _)

end DifferentialGeometry.RicciFlow.LongTime
