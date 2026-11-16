module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCorners
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageEdgeComponentModels
public import DifferentialGeometry.Geometry.Collapse.ClosedCutCover
public import DifferentialGeometry.Geometry.Collapse.ClosedStageExits

@[expose] public section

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

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

def edgeExitAt
    (facts : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (hE : (S.goodCut B hT hεr).edgeSet =
      gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1 ∩
        (S.chain.toStageChainWithPlanes.cutQ 1 ⁻¹' (S.goodCut B hT hεr).C₂ ∩
          {p | S.toE.toRowsSource.height p ≤ R.edgeLevel})) :
    EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero) :=
  ⟨facts, (stageEdgeBundle_models _ _ facts).some, hE⟩

theorem closed_rows_gate
    (X : SlimExit (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (facts : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (hE : (S.goodCut B hT hεr).edgeSet =
      gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1 ∩
        (S.chain.toStageChainWithPlanes.cutQ 1 ⁻¹' (S.goodCut B hT hεr).C₂ ∩
          {p | S.toE.toRowsSource.height p ≤ R.edgeLevel}))
    (cf : CircleCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero)
      (S.slimCutExit B hT hεr A zero X) (S.edgeExitAt B hT hεr A zero facts hE)
      (S.circleCutExitOfFacts B hT hεr A zero (S.edgeExitAt B hT hεr A zero facts hE)
        cf))
    (rims : JunctionRimFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut
      ((S.closedStagesAt B hT hεr A zero).rows (S.slimCutExit B hT hεr A zero X)
        (S.edgeExitAt B hT hεr A zero facts hE)
        (S.circleCutExitOfFacts B hT hεr A zero
          (S.edgeExitAt B hT hεr A zero facts hE) cf)))
    (hdesc : ∀ e, CornerDescent faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) := by
  obtain ⟨Rw, L⟩ := S.closed_rows_of_stage_exits B hT hεr A zero _ _ _ faces
    (JunctionRimExitWithCharts.ofCornerData faces rims hdesc hrank)
  exact ⟨Rw, L, exists_strongCertificate_of_rows Rw⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
