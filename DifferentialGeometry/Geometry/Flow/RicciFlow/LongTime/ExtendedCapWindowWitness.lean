module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialWitnessCeilings
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateLinkedCanonicalWindows

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling extendedFirstCeilingTerm extendedSecondCeilingTerm extendedTimeCeiling badSpatialWitnessCeiling badTransitionMargin)

namespace ObservedHistory
open DifferentialGeometry.RicciFlow.LongTime (coarseSpatialWitnessCeiling one_le_coarseSpatialWitnessCeiling coarseCanonicalConstant_le_coarseSpatialWitnessCeiling)

theorem extended_capWindow_witness_of_late_linked_records (Γ : ClosedBirthConstants) {P : OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (hP5L : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ᶠ k in atTop, ∃ (pp : CutoffParameters) (Rc : GeometricCutoffRecord (Kh k) (i k) pp),
          ∀ (b : ((Kh k).event (i k)).RetainedBoundaryIndex) (x : Topology.Manifold.ThreeBall),
            ∃ W : SpatialCanonicalWitness ((Kh k).event (i k)).outputMetric Γ.epsilon
              (LongTime.firstClosedTermCeiling.{u} LongTime.extendedFirstCeilingTerm.{u} Γ) (LongTime.secondClosedTermCeiling.{u} LongTime.extendedSecondCeilingTerm.{u} Γ)
              ((Rc.static b).inclusion ((Rc.static b).witness.cap x)),
              W.capTubeHasNeckChart Γ.epsilon := by
  intro ind c hc Kh i hlate
  obtain ⟨Rcap, mcap, εcap, hεcap, hW⟩ := DifferentialGeometry.RicciFlow.LongTime.capWitness_at_extendedFirstCeiling.{u} Γ
  filter_upwards [eventually_exists_canonicalWindowCutoffRecord_of_lateLinkedRecordsSupply hP5L ind c hc i hlate εcap Rcap mcap hεcap] with k hk
  obtain ⟨pp, Rc, hcan, hacc, hrad, hord⟩ := hk
  exact ⟨pp, Rc, fun b x => hW (Rc.static b) (hcan b) hacc hrad hord x⟩
end ObservedHistory
end DifferentialGeometry.RicciFlow.Surgery.Topology
