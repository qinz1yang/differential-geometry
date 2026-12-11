module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSuppliesFromAstra

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter TopologicalSpace
open scoped Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def EnhancedSurgeryProfile.toFull {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (E : EnhancedSurgeryProfile F δ)
    (h : hasFrontierCollarFull E.toAnalyticSurgeryProfile) : EnhancedSurgeryProfileFull F δ :=
  { toEnhancedSurgeryProfile := E
    frontier_collar_full := h }

theorem enhanced_surgery_full_existence_of_chain {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (hext : ∃ S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g,
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
        (records : CutoffRecords F q) (ε C1 C2 : ℝ),
        F.tower = S.tower ∧ ε = C.epsilon ∧
        (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
          q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy) ∧
        CanonicalConstantsSupply ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
        AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
        HistoryCanonicalSupply F q.neckRadius ε C1 C2 ∧
        (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
          (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
        Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply records ∧
        LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) ∧
        LinkedWindowsSupply records ∧ TimeDerivativeSupply F q.neckRadius C.Ctime ∧
        LateLinkedRecordsSupply F q ∧ LargerBallCanonicalLateSupply F ε C1 C2 ∧
        strongCanonicalSupply F q.neckRadius ε C1 C2 ∧
        CompatibleCapsSupply F q records ∧ FrontierCollarSupplyFull F q) :
    enhancedSurgeryFullExistence P g := by
  obtain ⟨_, F, q, κ, records, ε, C1, C2, -, rfl, ⟨hfixed, hrad, hord, hacc⟩, hconst, hκ, hκanti,
    hδanti, hρanti, hcan, hnc, hδlim, hrecent, hS8, hP1, hP2, hP5, hP6, hStrong, hCompat,
    hRFC⟩ := hext
  have hδ := supply1_of_astra q hδanti hδlim
  refine ⟨q.delta, F, hδ.1, hδ.2, ⟨EnhancedSurgeryProfile.toFull
    (enhancedProfileOfSupplies F q records _ C1 C2 κ (diagonalAccuracy q.delta) C.Ctime
      hρanti hconst (supply5_of_astra F q _ C1 C2 hcan)
      (supply6_of_astra F κ _ hκ hκanti hnc) (largerBallAccuracySupply_diagonal q hδanti) hS8 hrecent
      ⟨hP1, hP2, collarWindowSupply_of_static hfixed hrad hP3,
        coneEpsilonSupply_of_closedBirth C, hP5, hP6, hStrong, hCompat,
        modelConstraintsSupply_of_static hacc hord hrad hprof,
        frontierCollarSupply_of_full hRFC⟩) hRFC⟩⟩

end DifferentialGeometry.RicciFlow.LongTime
