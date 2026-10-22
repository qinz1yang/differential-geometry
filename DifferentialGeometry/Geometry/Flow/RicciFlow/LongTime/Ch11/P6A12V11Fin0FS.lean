import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DistLADriverBridgeGateHCTD
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6A12SlotsV10S14Hgw5P6HGW
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DistLargeWinDLW
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DistLADriverBridgeDLW
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CeilHnDefsCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6A12TopV8FnActualCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HP6bAssemblyV7LocDTFullCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DistLargeWinGateHCTDCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DistLADriverBridgeGateHCTDCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6NativeHSpineRecentCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HgwResJ11CH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HgwResD0CH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HinitRecTSlotP6HI
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HgwResDTV11
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HP6bAssemblyV7LocFin0FS
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6A12V11Fin2FS
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DistLADriverBridgeGateTH
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DistLargeWinGateMTR
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6A12TopV8FnActualHcap_C2_HPC
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6A12V11FinASM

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
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC_C11GT6 p6FineEta_C11GT6 p6FineEta_pos_C11GT6 epsW_CXOU2)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower_C11W capWindowRadius_C11E FineOf_C11G2 BudgetCertificate_C11GT2
  SameConstructionRetentionSupplyPlus_C11GT6 chainDiagonal_C11A C1P6_C11GT6 C2P6_C11GT6
  p6X1HN_CH2 p6X2HN_CH2 p6CtimeHN_CH2 p6BadCH2_CH2 htransMBadHN_CH2)
namespace ObservedHistory
open DifferentialGeometry.RicciFlow.Surgery (PreparedSpatialChain)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseCH2_CH2 one_le_p6CoarseCH2_CH2 p6CoarseC_le_p6CoarseCH2_CH2)

theorem a12EnhancedFull_v11fin0_FS
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    DifferentialGeometry.RicciFlow.LongTime.A12EnhancedFullConclusion_C11F P g := by
  obtain ⟨ε₁, hε₁, hDL⟩ := hdistLA_win_of_TRs_gate_MTR.{u}
  have hε₀G := (Classical.choose_spec hTRs_of_res_gate_TH.{u}).1
  have hGate := (Classical.choose_spec hTRs_of_res_gate_TH.{u}).2
  let e' : ClosedBirthConstants → ClosedBirthConstants → ℝ := fun Γ Γf =>
    min (min (min (εSel_W9S.{u} Γ Γf)
      (Classical.choose hTRs_of_res_gate_TH.{u})) ε₁)
      (min DifferentialGeometry.RicciFlow.LongTime.εProf_C11E.{u}
      (DifferentialGeometry.RicciFlow.LongTime.epsilon0_C11FR Γf.epsilon (DifferentialGeometry.RicciFlow.LongTime.chainC1_C11KD Γf)
        (DifferentialGeometry.RicciFlow.LongTime.chainC2_C11KD Γf) P))
  have hpos : ∀ Γ Γf, 0 < e' Γ Γf := fun Γ Γf =>
    lt_min (lt_min (lt_min (εSel_pos_W9S.{u} Γ Γf) hε₀G) hε₁)
      (lt_min DifferentialGeometry.RicciFlow.LongTime.εProf_pos_C11E.{u} (DifferentialGeometry.RicciFlow.LongTime.epsilon0_pos_C11FR.{u} _ _ _ _))
  obtain ⟨Rn, mn, hslot⟩ := DifferentialGeometry.RicciFlow.LongTime.hspineTwoLevelTime_of_recent_PB_CXW_CH2.{u} P g
  refine DifferentialGeometry.RicciFlow.LongTime.a12EnhancedFull_of_v8_collar_actual_hcap_CH2_HPC P g Rn mn hslot
    (hP6bTwoLevelTimeCollar_of_slots_v7_loc_v11fin0_hcap_hcol_FS P g e' hpos
      (fun _ _ => 4) (fun _ _ => le_rfl)
      (hinit_slot_P6HI P g e') (hrecT_slot_P6HI P g e')
      (hDL P g e' (fun _ _ => (min_le_left _ _).trans (min_le_right _ _))
        (hGate P g e'
          (fun _ _ => (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
          (fun _ _ => min_le_right _ _))))

theorem a12_v11fin0_apply_FS (P : OrientedThreeStage.{u}) (g : P.Metric) :
    type_of% (a12EnhancedFull_v11fin0_FS P g) :=
  a12EnhancedFull_v11fin0_FS P g

theorem fin2_of_fin0_FS (P : OrientedThreeStage.{u}) (g : P.Metric) :
    type_of% (a12EnhancedFull_v11fin0_FS P g) → type_of% (a12EnhancedFull_v11fin2_FS P g) :=
  fun h _ _ => h

theorem fin_of_fin0_FS (P : OrientedThreeStage.{u}) (g : P.Metric) :
    type_of% (a12EnhancedFull_v11fin0_FS P g) → type_of% (a12EnhancedFull_v11fin_ASM P g) :=
  fun h _ _ _ _ _ => h

end ObservedHistory
end DifferentialGeometry.RicciFlow.Surgery.Topology
