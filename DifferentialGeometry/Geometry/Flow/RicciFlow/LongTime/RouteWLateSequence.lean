module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CappedTowerCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.InitialRecordSlots
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargeWindowNeckCeilingDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelTimeFromRecentData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalLateTimeCoreFromLateLinkedRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorAreaObstructionOfAnalyticAdmissibility

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section
universe u
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
open Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling retainedFirstParameter retainedSecondParameter retainedTimeCeiling p6Bad retainedTransitionMargin)

namespace ObservedHistory
open DifferentialGeometry.RicciFlow.Surgery (PreparedSpatialChain)
open DifferentialGeometry.RicciFlow.LongTime (p6Coarse one_le_p6Coarse p6CoarseC_le_p6Coarse)

theorem a12EnhancedFull_v11fin0
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    DifferentialGeometry.RicciFlow.LongTime.enhancedSurgeryFullExistence P g := by
  obtain ⟨ε₁, hε₁, hDL⟩ := edist_le_add_one_of_traced_region_supply_of_neck_ceiling.{u}
  have hε₀G := (Classical.choose_spec hTRs_of_res_gate.{u}).1
  have hGate := (Classical.choose_spec hTRs_of_res_gate.{u}).2
  let e' : ClosedBirthConstants → ClosedBirthConstants → ℝ := fun Γ Γf =>
    min (min (min (εSel.{u} Γ Γf)
      (Classical.choose hTRs_of_res_gate.{u})) ε₁)
      (min DifferentialGeometry.RicciFlow.LongTime.εProf.{u}
      (DifferentialGeometry.RicciFlow.LongTime.epsilon0 Γf.epsilon (DifferentialGeometry.RicciFlow.LongTime.chainC1 Γf)
        (DifferentialGeometry.RicciFlow.LongTime.chainC2 Γf) P))
  have hpos : ∀ Γ Γf, 0 < e' Γ Γf := fun Γ Γf =>
    lt_min (lt_min (lt_min (εSel_pos.{u} Γ Γf) hε₀G) hε₁)
      (lt_min DifferentialGeometry.RicciFlow.LongTime.εProf_pos.{u} (DifferentialGeometry.RicciFlow.LongTime.epsilon0_pos.{u} _ _ _ _))
  obtain ⟨Rn, mn, hslot⟩ := DifferentialGeometry.RicciFlow.LongTime.largerBallScalarAt_of_recentData.{u} P g
  refine DifferentialGeometry.RicciFlow.LongTime.enhanced_surgery_full_existence_of_capped_collar P g Rn mn hslot
    (canonicalLateTimeCore_of_late_linked_records P g e' hpos
      (fun _ _ => 4) (fun _ _ => le_rfl)
      (hinit_slot P g e') (hrecT_slot P g e')
      (hDL P g e' (fun _ _ => (min_le_left _ _).trans (min_le_right _ _))
        (hGate P g e'
          (fun _ _ => (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
          (fun _ _ => min_le_right _ _))))

end ObservedHistory
end DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.RicciFlow.LongTime Set
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

theorem hasLateSequenceTests_of_thick_thin_and_obstruction
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (δ : ℝ → ℝ)
    (henh : LongTime.hasEnhancedAdmissibilityFull F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    hasLateSequenceTests F K := by
  have hadm : hasAnalyticAdmissibility F δ := LongTime.hasAnalyticAdmissibility_of_full henh
  intro slices htimes _
  obtain ⟨L⟩ := LongTime.exists_late_cut_family_of_enhanced F K δ henh hdec slices htimes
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
    (P : OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ ∧ hasLateSequenceTests F K := by
  obtain ⟨δ, F, ha, hd, hprofile⟩ := ObservedHistory.a12EnhancedFull_v11fin0 P g
  exact ⟨δ, F, ha, hd, LongTime.hasAnalyticAdmissibility_of_full hprofile,
    hasLateSequenceTests_of_thick_thin_and_obstruction F K δ hprofile hd⟩

theorem exists_surgery_with_late_sequence_tests_from_enhanced_surgery_existence
    (P : OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      (∀ t : ℝ, 0 ≤ t → 0 < δ t ∧ δ t < 1) ∧
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasCommonNeckAccuracy F δ ∧ hasLateSequenceTests F K := by
  obtain ⟨δ, F, ha, hd, ⟨H⟩, ht⟩ :=
    exists_admissible_surgery_with_late_sequence_tests_from_enhanced_surgery_existence P g K
  exact ⟨δ, F, H.commonNeckAccuracy.bounds, ha, hd, H.commonNeckAccuracy, ht⟩

theorem geometrizes_of_metric_from_enhanced_surgery_existence
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric) :
    Geometrizes M := by
  obtain ⟨δ, F, _, _, _, _, tests⟩ := exists_surgery_with_late_sequence_tests_from_enhanced_surgery_existence
    (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g lateDerivativeOrder
  exact geometrizes_of_late_slice_supply M F
    (components_geometrize_of_late_sequence_tests F lateDerivativeOrder
      staticDerivativeOrder_le_lateDerivativeOrder tests)

end DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.RicciFlow.LongTime Set
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_enhanced_surgery_with_late_sequence_tests_of_enhanced
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hA12' : ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasEnhancedAdmissibilityFull F δ)
    (K : ℕ) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasEnhancedAdmissibilityFull F δ ∧ hasLateSequenceTests F K := by
  obtain ⟨δ, F, ha, hd, hprofile⟩ := hA12'
  exact ⟨δ, F, ha, hd, hprofile,
    DifferentialGeometry.RicciFlow.LongTime.hasLateSequenceTests_of_thick_thin_and_obstruction F K δ hprofile hd⟩

theorem exists_admissible_surgery_with_late_sequence_tests_of_enhanced
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hA12' : ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasEnhancedAdmissibilityFull F δ)
    (K : ℕ) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ ∧ hasLateSequenceTests F K := by
  obtain ⟨δ, F, ha, hd, hprofile, ht⟩ :=
    exists_enhanced_surgery_with_late_sequence_tests_of_enhanced P g hA12' K
  exact ⟨δ, F, ha, hd, hasAnalyticAdmissibility_of_full hprofile, ht⟩

end DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.RicciFlow.LongTime Set
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_enhanced_surgery_with_late_sequence_tests
    (hA12' : enhancedSurgeryFullExistenceStatement.{u})
    (P : OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasEnhancedAdmissibilityFull F δ ∧ hasLateSequenceTests F K :=
  exists_enhanced_surgery_with_late_sequence_tests_of_enhanced P g (hA12' P g) K

theorem exists_admissible_surgery_with_late_sequence_tests
    (hA12' : enhancedSurgeryFullExistenceStatement.{u})
    (P : OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ ∧ hasLateSequenceTests F K := by
  obtain ⟨δ, F, ha, hd, hprofile⟩ := hA12' P g
  exact ⟨δ, F, ha, hd, hasAnalyticAdmissibility_of_full hprofile,
    DifferentialGeometry.RicciFlow.LongTime.hasLateSequenceTests_of_thick_thin_and_obstruction F K δ hprofile hd⟩

theorem exists_surgery_with_late_sequence_tests
    (hA12' : enhancedSurgeryFullExistenceStatement.{u})
    (P : OrientedThreeStage.{u}) (g : P.Metric) (K : ℕ) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      (∀ t : ℝ, 0 ≤ t → 0 < δ t ∧ δ t < 1) ∧
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasCommonNeckAccuracy F δ ∧ hasLateSequenceTests F K := by
  obtain ⟨δ, F, ha, hd, ⟨H⟩, ht⟩ :=
    exists_admissible_surgery_with_late_sequence_tests hA12' P g K
  exact ⟨δ, F, H.commonNeckAccuracy.bounds, ha, hd, H.commonNeckAccuracy, ht⟩

theorem geometrizes_of_metric
    (hA12' : enhancedSurgeryFullExistenceStatement.{u})
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric) :
    Geometrizes M := by
  obtain ⟨δ, F, _, _, _, _, tests⟩ := exists_surgery_with_late_sequence_tests hA12'
    (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g lateDerivativeOrder
  exact geometrizes_of_late_slice_supply M F
    (components_geometrize_of_late_sequence_tests F lateDerivativeOrder
      staticDerivativeOrder_le_lateDerivativeOrder tests)

end DifferentialGeometry.RicciFlow.LongTime
