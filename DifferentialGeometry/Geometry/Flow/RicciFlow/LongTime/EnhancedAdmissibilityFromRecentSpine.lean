module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSurgeryProfileFromTwoCombinedResidualEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalLateTimeCoreFromLateLinkedRecords

@[expose] public section

set_option autoImplicit false

noncomputable section
universe u
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
open Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling retainedFirstParameter retainedSecondParameter retainedTimeCeiling p6Bad retainedTransitionMargin)

namespace ObservedHistory
open DifferentialGeometry.RicciFlow.Surgery (PreparedSpatialChain)
open DifferentialGeometry.RicciFlow.LongTime (p6Coarse one_le_p6Coarse p6CoarseC_le_p6Coarse)

theorem enhanced_surgery_full_existence_of_recent_spine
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

theorem fin2_of_fin0 (P : OrientedThreeStage.{u}) (g : P.Metric) :
    type_of% (enhanced_surgery_full_existence_of_recent_spine P g) → type_of% (exists_enhancedSurgeryProfile_of_twoConj2Estimates P g) :=
  fun h _ _ => h

theorem fin_of_fin0 (P : OrientedThreeStage.{u}) (g : P.Metric) :
    type_of% (enhanced_surgery_full_existence_of_recent_spine P g) → type_of% (enhanced_surgery_full_existence_of_five_residual_estimates P g) :=
  fun h _ _ _ _ _ => h

end ObservedHistory
end DifferentialGeometry.RicciFlow.Surgery.Topology
