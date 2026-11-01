import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure ClosedStageGeometry {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} {B : ClosedBases74 S}
    (choice : ClosedCutChoice74 S B) (zero : ZeroDomainExit S) where
  slim : SlimStage74 W
  edge : EdgeStage74 W
  circle : StageProj74 W 2
  ιslim : slim.Base → ClosedBlock74 S
  ιedge : edge.Base → ClosedBlock74 S
  ιcircle : circle.Base → ClosedBlock74 S
  slim_ident : StageIdent M.ψ.toEquiv slim.toStageProj74 S.chain.slimMap ιslim
  edge_ident : StageIdentU M.ψ.toEquiv edge.toStageProj74
    (S.chain.toGaf02ChainE.cutQ 1) ιedge
    (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets 1)
  circle_ident : StageIdent M.ψ.toEquiv circle (S.chain.toGaf02ChainE.cutQ 0) ιcircle
  slim_C₃ : ιslim '' slim.C₃ = S.chain.slimC3
  slim_slab : ιslim '' slim.slabImage = S.chain.toChain.slimSlabImage
  slim_faces : ιslim '' slim.facePoints = S.chain.slimFacePoints
  edge_height : ∀ x : edge.parent,
    edge.height x = S.toE.toRowsSource.height (M.ψ.symm x)
  edge_level : edge.level = R.edgeLevel
  cut : StageCutChoice74 (assembleStages74 M zero.rows slim edge circle)
  cut_K₃ : ιslim '' cut.K₃ = choice.K₃.carrier
  cut_D₃ : ιslim '' cut.D₃ = choice.D₃.carrier
  cut_C₂ : ιedge '' cut.C₂ = choice.C₂
  cut_C₁ : ιcircle '' cut.C₁ = choice.C₁
  cut_edgeOpen : ιedge '' (cut.edgeBaseOpen : Set _) = choice.edgeBaseOpen
  cut_circleOpen : ιcircle '' (cut.circleBaseOpen : Set _) = choice.circleBaseOpen
  comp : Component cut.D₃ ≃ Component choice.D₃.carrier
  comp_eq : ∀ c, ιslim '' c.1 = (comp c).1

abbrev ClosedStageGeometry.A {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) : SmoothStageGeometry74 W (BoundaryTori.empty W) :=
  assembleStages74 M zero.rows P.slim P.edge P.circle

structure SlimCutExitWithCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) where
  pieces : SlimCutPieces74 P.A P.cut

structure EdgeCutExitWithCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) where
  facts : EdgeCutFacts74 P.A P.cut
  models : EdgeComponentModels (edgeBundle74 P.A P.cut facts)
  edgeSet_eq : choice.edgeSet =
    gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets 1 ∩
      (S.chain.toGaf02ChainE.cutQ 1 ⁻¹' choice.C₂ ∩
        {p | S.toE.toRowsSource.height p ≤ R.edgeLevel})

structure CircleCutExitWithCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) where
  facts : CircleCutFacts74 P.A P.cut
  cover : CutCoverFacts74 P.A P.cut

def ClosedStageGeometry.rows {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) (slim : SlimCutExitWithCharts P)
    (edge : EdgeCutExitWithCharts P) (final : CircleCutExitWithCharts P) :
    StageCutRows74 P.A P.cut where
  slim := slim.pieces
  edgeFacts := edge.facts
  circleFacts := final.facts
  edgeModels := edge.models

structure JunctionFaceExitWithCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) (slim : SlimCutExitWithCharts P)
    (edge : EdgeCutExitWithCharts P) (final : CircleCutExitWithCharts P) where
  facts : JunctionFaceFacts74 P.A P.cut (P.rows slim edge final)

structure JunctionRimExitWithCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) (slim : SlimCutExitWithCharts P)
    (edge : EdgeCutExitWithCharts P) (final : CircleCutExitWithCharts P)
    (faces : JunctionFaceExitWithCharts P slim edge final) where
  facts : JunctionRimFacts74 P.A P.cut (P.rows slim edge final)
  corners : CornerCutFacts74 faces.facts facts

def ClosedStageGeometry.geometry {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) (slim : SlimCutExitWithCharts P)
    (edge : EdgeCutExitWithCharts P) (final : CircleCutExitWithCharts P)
    (faces : JunctionFaceExitWithCharts P slim edge final)
    (rims : JunctionRimExitWithCharts P slim edge final faces) :
    StageCutGeometry74 P.A P.cut where
  rows := P.rows slim edge final
  cover := final.cover
  faces := faces.facts
  rims := rims.facts
  corners := rims.corners

structure ClosedGeometricExports {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S) where
  choice : ClosedCutChoice74 S B
  zero : ZeroDomainExit S
  stages : ClosedStageGeometry choice zero
  slim : SlimCutExitWithCharts stages
  edge : EdgeCutExitWithCharts stages
  remainder : CircleCutExitWithCharts stages
  faces : JunctionFaceExitWithCharts stages slim edge remainder
  rims : JunctionRimExitWithCharts stages slim edge remainder faces

end DifferentialGeometry.Geometry.Collapse
