import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6CeilHnDefsCHN
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6LateRecordsSixP6H6
import DifferentialGeometry.Topology.ThreeManifold.EventData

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
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal C1P6 C2P6 extendedFirstCeilingTerm extendedSecondCeilingTerm extendedTimeCeiling p6BadCHN htransMBadHN_CHN)

namespace ObservedHistory
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseCHN one_le_p6CoarseCHN p6CoarseC_le_p6CoarseCHN)

theorem hcapWL_std_of_P5L_P6HPB_CHN (Γ : ClosedBirthConstants) {P : OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (hP5L : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ᶠ k in atTop, ∃ (pp : CutoffParameters) (Rc : GeometricCutoffRecord (Kh k) (i k) pp),
          ∀ (b : ((Kh k).event (i k)).RetainedBoundaryIndex) (x : ThreeBall),
            ∃ W : SpatialCanonicalWitness ((Kh k).event (i k)).outputMetric Γ.epsilon
              (LongTime.C1P6.{u} LongTime.extendedFirstCeilingTerm.{u} Γ) (LongTime.C2P6.{u} LongTime.extendedSecondCeilingTerm.{u} Γ)
              ((Rc.static b).inclusion ((Rc.static b).witness.cap x)),
              W.capTubeHasNeckChart Γ.epsilon := by
  intro ind c hc Kh i hlate
  obtain ⟨Rcap, mcap, εcap, hεcap, hW⟩ := DifferentialGeometry.RicciFlow.LongTime.capWitness_at_C1P6HN_CHN.{u} Γ
  filter_upwards [hrec_of_P5L_P6H6 hP5L ind c hc i hlate εcap Rcap mcap hεcap] with k hk
  obtain ⟨pp, Rc, hcan, hacc, hrad, hord⟩ := hk
  exact ⟨pp, Rc, fun b x => hW (Rc.static b) (hcan b) hacc hrad hord x⟩
end ObservedHistory
end DifferentialGeometry.RicciFlow.Surgery.Topology
