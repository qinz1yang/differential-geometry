module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorAreaObstructionOfAnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedAdmissibilityFromRecentSpine

@[expose] public section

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

theorem hasLateSequenceTests_of_thick_thin_and_obstruction
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (henh : LongTime.hasEnhancedAdmissibilityFull F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    hasLateSequenceTests F K := by
  have hadm : hasAnalyticAdmissibility F δ := LongTime.hasAnalyticAdmissibility_of_full henh
  intro slices htimes hnonempty
  obtain ⟨L⟩ := LongTime.exists_late_cut_family_of_enhanced F K hK δ henh hdec slices htimes
    hnonempty
  obtain ⟨A, hA, htests⟩ := L.exists_late_tests_of_derivative_bounds
    (LongTime.late_derivative_tests_of_flow_of_enhanced F K δ henh hdec slices htimes
      L)
  refine ⟨A, hA, ?_⟩
  intro w hw hc
  obtain ⟨N, hn⟩ := htests w hw hc
  refine ⟨max N L.first, ?_⟩
  intro j hj C
  exact ⟨L.decomposition j C, hn j ((le_max_left _ _).trans hj) C,
    hasAttainedExteriorAreaObstructionAfter_of_analyticAdmissibility K δ hadm hdec L j
      ((le_max_right _ _).trans hj) C⟩

theorem exists_admissible_surgery_with_late_sequence_tests_from_enhanced_surgery_existence
    (P : OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) (hK : lateDerivativeOrder ≤ K) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ ∧ hasLateSequenceTests F K := by
  obtain ⟨δ, F, ha, hd, hprofile⟩ := ObservedHistory.enhanced_surgery_full_existence_of_recent_spine P g
  exact ⟨δ, F, ha, hd, LongTime.hasAnalyticAdmissibility_of_full hprofile,
    hasLateSequenceTests_of_thick_thin_and_obstruction F K hK δ hprofile hd⟩

theorem exists_surgery_with_late_sequence_tests_from_enhanced_surgery_existence
    (P : OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) (hK : lateDerivativeOrder ≤ K) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      (∀ t : ℝ, 0 ≤ t → 0 < δ t ∧ δ t < 1) ∧
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasCommonNeckAccuracy F δ ∧ hasLateSequenceTests F K := by
  obtain ⟨δ, F, ha, hd, ⟨H⟩, ht⟩ :=
    exists_admissible_surgery_with_late_sequence_tests_from_enhanced_surgery_existence P g K hK
  exact ⟨δ, F, H.commonNeckAccuracy.bounds, ha, hd, H.commonNeckAccuracy, ht⟩

theorem geometrizes_of_metric_from_enhanced_surgery_existence
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric) :
    Geometrizes M := by
  obtain ⟨δ, F, _, _, _, _, tests⟩ := exists_surgery_with_late_sequence_tests_from_enhanced_surgery_existence
    (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g
    lateDerivativeOrder le_rfl
  exact geometrizes_of_late_slice_supply M F
    (components_geometrize_of_late_sequence_tests F lateDerivativeOrder
      staticDerivativeOrder_le_lateDerivativeOrder tests)

end DifferentialGeometry.RicciFlow.LongTime
