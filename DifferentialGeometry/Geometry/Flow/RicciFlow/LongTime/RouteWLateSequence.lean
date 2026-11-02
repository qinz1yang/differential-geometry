import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RouteWLateSequenceCore
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.RouteWLateSequence
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.RicciFlow.LongTime Set
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_enhanced_surgery_with_late_sequence_tests
    (hA12' : enhancedSurgeryFullExistenceStatement.{u})
    (P : OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) (hK : lateDerivativeOrder ≤ K) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasEnhancedAdmissibilityFull F δ ∧ hasLateSequenceTests F K :=
  exists_enhanced_surgery_with_late_sequence_tests_of_enhanced P g (hA12' P g) K hK

theorem exists_admissible_surgery_with_late_sequence_tests
    (hA12' : enhancedSurgeryFullExistenceStatement.{u})
    (P : OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) (hK : lateDerivativeOrder ≤ K) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ ∧ hasLateSequenceTests F K := by
  obtain ⟨δ, F, ha, hd, hprofile⟩ := hA12' P g
  exact ⟨δ, F, ha, hd, hasAnalyticAdmissibility_of_full hprofile,
    DifferentialGeometry.RicciFlow.LongTime.hasLateSequenceTests_of_thick_thin_and_obstruction_routeW F K hK δ hprofile hd⟩

theorem exists_surgery_with_late_sequence_tests
    (hA12' : enhancedSurgeryFullExistenceStatement.{u})
    (P : OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) (hK : lateDerivativeOrder ≤ K) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      (∀ t : ℝ, 0 ≤ t → 0 < δ t ∧ δ t < 1) ∧
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasCommonNeckAccuracy F δ ∧ hasLateSequenceTests F K := by
  obtain ⟨δ, F, ha, hd, ⟨H⟩, ht⟩ :=
    exists_admissible_surgery_with_late_sequence_tests hA12' P g K hK
  exact ⟨δ, F, H.commonNeckAccuracy.bounds, ha, hd, H.commonNeckAccuracy, ht⟩

theorem geometrizes_of_metric
    (hA12' : enhancedSurgeryFullExistenceStatement.{u})
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric) :
    Geometrizes M := by
  obtain ⟨δ, F, _, _, _, _, tests⟩ := exists_surgery_with_late_sequence_tests hA12'
    (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g
    lateDerivativeOrder le_rfl
  exact geometrizes_of_late_slice_supply M F
    (components_geometrize_of_late_sequence_tests F lateDerivativeOrder
      staticDerivativeOrder_le_lateDerivativeOrder tests)

end DifferentialGeometry.RicciFlow.LongTime
