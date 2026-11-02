import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongSupplyPack
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open Set Filter TopologicalSpace
open scoped Topology NNReal ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem strongCanonicalSupply_of_pointwise_full {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε C1 C2 : ℝ}
    (hfull : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier, (ρ s.time ^ 2)⁻¹ < metricScalarAt s.metric x →
      ∃ W : SpatialCanonicalWitness s.metric ε C1 C2 x,
        W.capTubeHasNeckChart ε ∧
        ∀ nk, W.alternative = SpatialCanonicalAlternative.neck nk →
          ∃ (s' : ℝ)
            (G : s.stage.IncomingSlab (s.history.time (Fin.last s.history.eventCount)) s'),
            (∀ τ ∈ Icc (s.history.time (Fin.last s.history.eventCount)) s.time,
              G.flow.base.metric τ = s.history.stageMetric (Fin.last s.history.eventCount) τ) ∧
            s.history.HistoryStrongNeckFull (Fin.last s.history.eventCount) G ε x s.time) :
    strongCanonicalSupply F ρ ε C1 C2 := by
  obtain ⟨T, hT⟩ := hfull
  refine ⟨T, fun s hs x hR => ?_⟩
  obtain ⟨W, hW, hneck⟩ := hT s hs x hR
  refine ⟨W, hW, fun nk hnk => ?_⟩
  obtain ⟨s', G, hG, hF⟩ := hneck nk hnk
  exact strongNeckBranch_of_full s.history hG rfl
    (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR) hF

theorem strongCanonicalSupply_of_towerFull {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε C1 C2 : ℝ}
    (hfull : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier, (ρ s.time ^ 2)⁻¹ < metricScalarAt s.metric x →
      ∃ W : SpatialCanonicalWitness s.metric ε C1 C2 x,
        W.capTubeHasNeckChart ε ∧
        ∀ nk, W.alternative = SpatialCanonicalAlternative.neck nk →
          ∃ (s' : ℝ)
            (G : s.stage.IncomingSlab (s.history.time (Fin.last s.history.eventCount)) s'),
            (∀ τ ∈ Icc (s.history.time (Fin.last s.history.eventCount)) s.time,
              G.flow.base.metric τ = s.history.stageMetric (Fin.last s.history.eventCount) τ) ∧
            s.history.HistoryStrongNeckFull (Fin.last s.history.eventCount) G ε x s.time) :
    StrongCanonicalSupply F ρ ε C1 C2 :=
  strongCanonicalSupply_of_backwardTrace (strongCanonicalSupply_of_pointwise_full hfull)

theorem a12Enhanced_of_chain_towerFull {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (hext : ∃ S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g,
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
        (∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
          ∀ x : s.stage.Carrier, (q.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x →
          ∃ W : SpatialCanonicalWitness s.metric ε C1 C2 x,
            W.capTubeHasNeckChart ε ∧
            ∀ nk, W.alternative = SpatialCanonicalAlternative.neck nk →
              ∃ (s' : ℝ)
                (G : s.stage.IncomingSlab (s.history.time (Fin.last s.history.eventCount)) s'),
                (∀ τ ∈ Icc (s.history.time (Fin.last s.history.eventCount)) s.time,
                  G.flow.base.metric τ =
                    s.history.stageMetric (Fin.last s.history.eventCount) τ) ∧
                s.history.HistoryStrongNeckFull (Fin.last s.history.eventCount) G ε x
                  s.time) ∧
        CompatibleCapsSupply F q records ∧ FrontierCollarSupply F q) :
    enhancedSurgeryExistence P g := by
  obtain ⟨S, F, q, κ, records, ε, C1, C2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, hfull, h19, h20⟩ := hext
  exact a12Enhanced_of_chain hP3 hprof ⟨S, F, q, κ, records, ε, C1, C2, h1, h2, h3, h4,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    strongCanonicalSupply_of_pointwise_full hfull, h19, h20⟩

end DifferentialGeometry.RicciFlow.LongTime
