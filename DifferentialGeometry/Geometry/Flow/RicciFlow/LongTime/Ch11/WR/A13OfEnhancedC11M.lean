import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12EnhancedC11E
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.WR.EnhancedBridgeC11M
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.A13Final_S153

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem late_derivative_tests_of_flow_of_enhanced_C11M {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : LongTime.hasEnhancedAdmissibilityFull_C11F F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (L : LateCutFamily F K slices) : L.hasEventualDerivativeBounds := by
  have hadm' : hasAnalyticAdmissibility F δ := hasAnalyticAdmissibility_of_full_C11F hadm
  obtain ⟨E⟩ := hadm
  exact LongTime.A13_of_supplies_S153 (F := F) (K := K) (hK := hK) (δ := δ) (hadm := hadm')
    (hdec := hdec) (slices := slices) (htimes := htimes) (hnonempty := hnonempty) (L := L)
    (Hp := E.toAnalyticSurgeryProfile)
    (hP1 := p1_O2_of_C11M _ E.linked_windows) (Ctime := E.Ctime)
    (hP2 := p2_O2_of_C11M _ _ E.time_derivative) (hP3 := p3_O2_of_C11M _ E.collar_window)
    (hP4 := p4_O2_of_C11M _ E.epsilon_cone) (hP6 := p6_S23_of_C11M _ E.larger_ball_canonical)
    (hP5 := p5_O13_of_C11M _ E.late_linked_records)
    (hcompat := compat_S58_of_C11M _ E.compatible_cap_records)
    (hStrong := hStrong_of_C11M _ E.strongV1) (hprof := hprof_of_C11M _ E.model_constraints)
    (heps := heps_of_C11M _ E.epsilon_cone) (hRFCa := hRFCa_of_C11M _ E.frontier_collar_full)
    (hCapWin := hCapWin_of_C11M _)

end DifferentialGeometry.RicciFlow.LongTime
