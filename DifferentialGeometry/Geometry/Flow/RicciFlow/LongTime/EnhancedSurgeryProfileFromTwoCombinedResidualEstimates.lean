import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSurgeryProfileFromTwoResidualEstimates
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalLateTimeCoreFromConjugateJointGapResolventsAndCollar
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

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

theorem exists_enhancedSurgeryProfile_of_twoConj2Estimates
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∀ (_hresJF :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εSel.{u} Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = LongTime.firstClosedTermCeiling.{u} LongTime.retainedFirstParameter.{u} Γ →
      C2 = LongTime.secondClosedTermCeiling.{u} LongTime.retainedSecondParameter.{u} Γ →
      Ctime = LongTime.retainedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      crossingKernelResidual F q ε C1 C2 Ctime T₀ (fun _ => (0 : ℝ)) a₀)
    (_hresJF8 :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εSel.{u} Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = LongTime.firstClosedTermCeiling.{u} LongTime.retainedFirstParameter.{u} Γ →
      C2 = LongTime.secondClosedTermCeiling.{u} LongTime.retainedSecondParameter.{u} Γ →
      Ctime = LongTime.retainedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      crossingKernelResidualWithNeckCeiling F q ε C1 C2 Ctime T₀ (fun _ => (0 : ℝ)) a₀),
    DifferentialGeometry.RicciFlow.LongTime.enhancedSurgeryFullExistence P g := by
  intro hresJF hresJF8
  obtain ⟨ε₁, hε₁, hDL⟩ := edist_le_add_one_of_traced_region_supply_of_neck_ceiling.{u}
  have hε₀G := (Classical.choose_spec hTRs_of_res_gate.{u}).1
  have hGate := (Classical.choose_spec hTRs_of_res_gate.{u}).2
  let e' : ClosedBirthConstants → ClosedBirthConstants → ℝ := fun Γ Γf =>
    min (min (min (εSel.{u} Γ Γf)
      (Classical.choose hTRs_of_res_gate.{u})) ε₁)
      (min DifferentialGeometry.RicciFlow.LongTime.εProf.{u}
      (DifferentialGeometry.RicciFlow.LongTime.epsilon0 Γf.epsilon (DifferentialGeometry.RicciFlow.LongTime.chainC1 Γf)
        (DifferentialGeometry.RicciFlow.LongTime.chainC2 Γf) P))
  have hm : ∀ Γ Γf, e' Γ Γf ≤ εSel.{u} Γ Γf := fun _ _ =>
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hpos : ∀ Γ Γf, 0 < e' Γ Γf := fun Γ Γf =>
    lt_min (lt_min (lt_min (εSel_pos.{u} Γ Γf) hε₀G) hε₁)
      (lt_min DifferentialGeometry.RicciFlow.LongTime.εProf_pos.{u} (DifferentialGeometry.RicciFlow.LongTime.epsilon0_pos.{u} _ _ _ _))
  obtain ⟨Rn, mn, hslot⟩ := DifferentialGeometry.RicciFlow.LongTime.largerBallScalarAt_of_recentData.{u} P g
  refine DifferentialGeometry.RicciFlow.LongTime.a12EnhancedFull_of_collar_hcap P g Rn mn hslot
    (canonicalLateTimeCore_of_conjugate_joint_gap_resolvents_collar P g e' hpos
      (fun _ _ => 4) (fun _ _ => le_rfl)
      ?_ ?_ (hinit_slot P g e') (hrecT_slot P g e')
      (hDL P g e' (fun _ _ => (min_le_left _ _).trans (min_le_right _ _))
        (hGate P g e'
          (fun _ _ => (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
          (fun _ _ => min_le_right _ _))))
  · intro pB Γ Γf hfine he1 he2 Cdist εR T hbud hS F q hFT hq hacc
    exact hresJF hfine he1 he2 Cdist εR T hbud hS F q hFT hq (hacc.trans (hm Γ Γf))
  · intro pB Γ Γf hfine he1 he2 Cdist εR T hbud hS F q hFT hq hacc
    exact hresJF8 hfine he1 he2 Cdist εR T hbud hS F q hFT hq (hacc.trans (hm Γ Γf))

theorem enhanced_admissibility_from_two_residuals_of_two_conjugate_estimates (P : OrientedThreeStage.{u}) (g : P.Metric) :
    type_of% (exists_enhancedSurgeryProfile_of_twoConj2Estimates P g) → type_of% (a12EnhancedFull_v11fin2 P g) := by
  intro h hJF hJF8
  refine h ?_ ?_
  · intro pB Γ Γf hfine he1 he2 Cdist εR T hbud hS F q hFT hq hacc hrad hord a₀ ha₀ hHI
    obtain ⟨Θ, hΘ⟩ := hJF hfine he1 he2 Cdist εR T hbud hS F q hFT hq hacc hrad hord ha₀ hHI
    refine ⟨Θ, ?_⟩
    intro ε C1 C2 Ctime Ctime₀ T₀ h1 h2 h3 h4 h5 h6
    exact crossing_kernel_residual_of_driver_crossing_residual_with_recent_cutoff_supply (hΘ h1 h2 h3 h4 h5 h6)
  · intro pB Γ Γf hfine he1 he2 Cdist εR T hbud hS F q hFT hq hacc hrad hord a₀ ha₀ hHI
    obtain ⟨Θ, hΘ⟩ := hJF8 hfine he1 he2 Cdist εR T hbud hS F q hFT hq hacc hrad hord ha₀ hHI
    refine ⟨Θ, ?_⟩
    intro ε C1 C2 Ctime Ctime₀ T₀ h1 h2 h3 h4 h5 h6
    exact crossing_kernel_residual_with_neck_ceiling_of_driver_crossing_residual_with_neck_ceiling_and_recent_cutoff_supply (hΘ h1 h2 h3 h4 h5 h6)

theorem enhanced_admissibility_from_one_residual_of_two_conjugate_estimates (P : OrientedThreeStage.{u}) (g : P.Metric) :
    type_of% (exists_enhancedSurgeryProfile_of_twoConj2Estimates P g) → type_of% (a12EnhancedFull_v11fin P g) :=
  fun h => fin_of_fin2 P g (enhanced_admissibility_from_two_residuals_of_two_conjugate_estimates P g h)

end ObservedHistory
end DifferentialGeometry.RicciFlow.Surgery.Topology
