import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedSuppliesFromAstraC11P2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileFullC11F

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter TopologicalSpace
open scoped Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def EnhancedSurgeryProfile_C11E.toFull_C12X {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (E : EnhancedSurgeryProfile_C11E F δ)
    (h : RFCaFull_C11F E.toAnalyticSurgeryProfile) : EnhancedSurgeryProfileFull_C11F F δ :=
  { toEnhancedSurgeryProfile_C11E := E
    frontier_collar_full := h }

theorem a12EnhancedFull_of_chain_C12X {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (hP3 : CollarWindowSupply_C11E.{u} pBase)
    (hprof : ModelConstraintsSupply_C11E pBase εProf_C11E.{u})
    (hext : ∃ S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g,
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
        (records : CutoffRecords_C11S F q) (ε C1 C2 : ℝ),
        F.tower = S.tower ∧ ε = C.epsilon ∧
        (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
          q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy) ∧
        CanonicalConstantsSupply_C11S ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
        AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
        HistoryCanonicalSupply_C11S F q.neckRadius ε C1 C2 ∧
        (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
          (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
        Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply_C11S records ∧
        LargerBallScalarLargeSupply_C11S F q.delta (diagonalAccuracy_C11S q.delta) ∧
        LinkedWindowsSupply_C11E records ∧ TimeDerivativeSupply_C11E F q.neckRadius C.Ctime ∧
        LateLinkedRecordsSupply_C11E F q ∧ LargerBallCanonicalLateSupply_C11E F ε C1 C2 ∧
        StrongCanonicalSupplyV2_C11E F q.neckRadius ε C1 C2 ∧
        CompatibleCapsSupply_C11E F q records ∧ FrontierCollarSupplyFull_C11F F q) :
    A12EnhancedFullConclusion_C11F P g := by
  obtain ⟨_, F, q, κ, records, ε, C1, C2, -, rfl, ⟨hfixed, hrad, hord, hacc⟩, hconst, hκ, hκanti,
    hδanti, hρanti, hcan, hnc, hδlim, hrecent, hS8, hP1, hP2, hP5, hP6, hStrong, hCompat,
    hRFC⟩ := hext
  have hδ := supply1_of_astra_C11A q hδanti hδlim
  refine ⟨q.delta, F, hδ.1, hδ.2, ⟨EnhancedSurgeryProfile_C11E.toFull_C12X
    (enhancedProfileOfSupplies_C11E F q records _ C1 C2 κ (diagonalAccuracy_C11S q.delta) C.Ctime
      hρanti hconst (supply5_of_astra_C11A F q _ C1 C2 hcan)
      (supply6_of_astra_C11A F κ _ hκ hκanti hnc) (supply7_of_astra_C11A q hδanti) hS8 hrecent
      ⟨hP1, hP2, collarWindowSupply_of_static_C11P2 hfixed hrad hP3,
        coneEpsilonSupply_of_closedBirth_C11P2 C, hP5, hP6, hStrong, hCompat,
        modelConstraintsSupply_of_static_C11P2 hacc hord hrad hprof,
        frontierCollarSupply_of_full_C11F hRFC⟩) hRFC⟩⟩

end DifferentialGeometry.RicciFlow.LongTime
