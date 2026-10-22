import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12GapTopV7TwoC11G7B
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6FinalCoarseBadTopP6FK
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SmallDeltaRecordsP6HD
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6LateRecordsSixP6H6
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6Gamma2ContractC11G2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HP6bAssemblyP6HPB
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CeilHnDefsCH2

set_option autoImplicit false

noncomputable section
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC_C11GT6 p6FineEta_C11GT6 p6FineEta_pos_C11GT6 epsW_CXOU2)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower_C11W capWindowRadius_C11E FineOf_C11G2 BudgetCertificate_C11GT2
  SameConstructionRetentionSupplyPlus_C11GT6 chainDiagonal_C11A C1P6_C11GT6 C2P6_C11GT6
  p6X1HN_CH2 p6X2HN_CH2 p6CtimeHN_CH2 p6BadCH2_CH2 htransMBadHN_CH2)
namespace ObservedHistory
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseCH2_CH2 one_le_p6CoarseCH2_CH2 p6CoarseC_le_p6CoarseCH2_CH2)

theorem hcapWL_std_of_P5L_P6HPB_CH2 (Γ : ClosedBirthConstants) {P : OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (hP5L : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply_C11E F q) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale_P6N (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ᶠ k in atTop, ∃ (pp : CutoffParameters) (Rc : GeometricCutoffRecord (Kh k) (i k) pp),
          ∀ (b : ((Kh k).event (i k)).RetainedBoundaryIndex) (x : ThreeBall),
            ∃ W : SpatialCanonicalWitness ((Kh k).event (i k)).outputMetric Γ.epsilon
              (C1P6_C11GT6.{u} p6X1HN_CH2.{u} Γ) (C2P6_C11GT6.{u} p6X2HN_CH2.{u} Γ)
              ((Rc.static b).inclusion ((Rc.static b).witness.cap x)),
              W.capTubeHasNeckChart Γ.epsilon := by
  intro ind c hc Kh i hlate
  obtain ⟨Rcap, mcap, εcap, hεcap, hW⟩ := DifferentialGeometry.RicciFlow.LongTime.capWitness_at_C1P6HN_CH2.{u} Γ
  filter_upwards [hrec_of_P5L_P6H6 hP5L ind c hc i hlate εcap Rcap mcap hεcap] with k hk
  obtain ⟨pp, Rc, hcan, hacc, hrad, hord⟩ := hk
  exact ⟨pp, Rc, fun b x => hW (Rc.static b) (hcan b) hacc hrad hord x⟩
end ObservedHistory
end DifferentialGeometry.RicciFlow.Surgery.Topology
