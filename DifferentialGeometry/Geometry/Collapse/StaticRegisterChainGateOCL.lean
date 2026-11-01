import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCorners
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsAtOCL
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeComponentModelsEIMExits

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (zero : ZeroDomainExit S)

def edgeExitAt
    (facts : EdgeCutFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (hE : (S.goodCut B hT hεr).edgeSet =
      gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets 1 ∩
        (S.chain.toGaf02ChainE.cutQ 1 ⁻¹' (S.goodCut B hT hεr).C₂ ∩
          {p | S.toE.toRowsSource.height p ≤ R.edgeLevel})) :
    EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero) :=
  ⟨facts, (edgeBundle74_models _ _ facts).some, hE⟩

theorem closed_rows_gate
    (X : SlimExit74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (facts : EdgeCutFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (hE : (S.goodCut B hT hεr).edgeSet =
      gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets 1 ∩
        (S.chain.toGaf02ChainE.cutQ 1 ⁻¹' (S.goodCut B hT hεr).C₂ ∩
          {p | S.toE.toRowsSource.height p ≤ R.edgeLevel}))
    (cf : CircleCutFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero)
      (S.zsp04ExitAt B hT hεr A zero X) (S.edgeExitAt B hT hεr A zero facts hE)
      (S.fdc03RemainderAt B hT hεr A zero (S.edgeExitAt B hT hεr A zero facts hE)
        cf))
    (rims : JunctionRimFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut
      ((S.closedStagesAt B hT hεr A zero).rows (S.zsp04ExitAt B hT hεr A zero X)
        (S.edgeExitAt B hT hεr A zero facts hE)
        (S.fdc03RemainderAt B hT hεr A zero
          (S.edgeExitAt B hT hεr A zero facts hE) cf)))
    (hdesc : ∀ e, CornerDescent74 faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank74 faces.facts rims e, Nonempty (CornerDescended74 K)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) := by
  obtain ⟨Rw, L⟩ := S.closed_rows_of_stage_exits B hT hεr A zero _ _ _ faces
    (JunctionRimExitWithCharts.ofCornerData faces rims hdesc hrank)
  exact ⟨Rw, L, exists_strongCertificate_of_rows Rw⟩

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
