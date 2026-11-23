module

public import DifferentialGeometry.Geometry.Collapse.ClosedModelCusp
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.CutCore
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeSublevel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkRelations
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageGlobal

@[expose] public section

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

abbrev ClosedChainBlock {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) : Type :=
  BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => ℝ²)

abbrev assembleStages {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    (M : Boundary.ClosedModel W g) (Zr : ZeroDomains W) (sl : SlimSubmersion W) (ed : EdgeHeightSubmersion W)
    (ci : SmoothSubmersion W 2) : SmoothDecompositionGeometry W (BoundaryTori.empty W) where
  zero := Zr
  cusp := M.cusp
  slim := sl
  edge := ed
  circle := ci

structure ZeroDomainExit {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) where
  rows : ZeroDomains W
  link : ZeroLink M.ψ.toEquiv rows S.zeroDomain S.zeroInnerBall S.zeroOuterBall S.zero

structure ClosedStageGeometryWithoutCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    (choice : ClosedCutChoice S B) (zero : ZeroDomainExit S) where
  slim : SlimSubmersion W
  edge : EdgeHeightSubmersion W
  circle : SmoothSubmersion W 2
  ιslim : slim.Base → ClosedChainBlock S
  ιedge : edge.Base → ClosedChainBlock S
  ιcircle : circle.Base → ClosedChainBlock S
  slim_ident : StageIdent M.ψ.toEquiv slim.toSmoothSubmersion S.chain.slimMap ιslim
  edge_ident : StageIdent M.ψ.toEquiv edge.toSmoothSubmersion
    (S.chain.toStageChainWithPlanes.cutQ 1) ιedge
  circle_ident : StageIdent M.ψ.toEquiv circle (S.chain.toStageChainWithPlanes.cutQ 0) ιcircle
  slim_C₃ : ιslim '' slim.C₃ = S.chain.slimC3
  slim_slab : ιslim '' slim.slabImage = S.chain.toChain.slimSlabImage
  slim_faces : ιslim '' slim.facePoints = S.chain.slimFacePoints
  edge_height : ∀ x : edge.parent,
    edge.height x = S.toE.toRowsSource.height (M.ψ.symm x)
  edge_level : edge.level = R.edgeLevel
  cut : CutChoice (assembleStages M zero.rows slim edge circle)
  cut_K₃ : ιslim '' cut.K₃ = choice.K₃.carrier
  cut_D₃ : ιslim '' cut.D₃ = choice.D₃.carrier
  cut_C₂ : ιedge '' cut.C₂ = choice.C₂
  cut_C₁ : ιcircle '' cut.C₁ = choice.C₁
  cut_edgeOpen : ιedge '' (cut.edgeBaseOpen : Set _) = choice.edgeBaseOpen
  cut_circleOpen : ιcircle '' (cut.circleBaseOpen : Set _) = choice.circleBaseOpen
  comp : Component cut.D₃ ≃ Component choice.D₃.carrier
  comp_eq : ∀ c, ιslim '' c.1 = (comp c).1

abbrev ClosedStageGeometryWithoutCharts.A {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometryWithoutCharts choice zero) : SmoothDecompositionGeometry W (BoundaryTori.empty W) :=
  assembleStages M zero.rows P.slim P.edge P.circle

structure SlimCutExit {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometryWithoutCharts choice zero) where
  pieces : SlimCutPieces P.A P.cut

structure EdgeCutExit {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometryWithoutCharts choice zero) where
  facts : EdgeCutFacts P.A P.cut
  models : EdgeComponentModels (edgeBundleOfCut P.A P.cut facts)
  edgeSet_eq : choice.edgeSet = S.chain.toStageChainWithPlanes.cutQ 1 ⁻¹' choice.C₂ ∩
    {p | S.toE.toRowsSource.height p ≤ R.edgeLevel}

structure CircleCutExit {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometryWithoutCharts choice zero) where
  facts : CircleCutFacts P.A P.cut
  cover : CutCoverFacts P.A P.cut

def ClosedStageGeometryWithoutCharts.rows {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometryWithoutCharts choice zero) (slim : SlimCutExit P)
    (edge : EdgeCutExit P) (final : CircleCutExit P) :
    CutRows P.A P.cut where
  slim := slim.pieces
  edgeFacts := edge.facts
  circleFacts := final.facts
  edgeModels := edge.models

structure JunctionFaceExit {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometryWithoutCharts choice zero) (slim : SlimCutExit P)
    (edge : EdgeCutExit P) (final : CircleCutExit P) where
  facts : JunctionFaceFacts P.A P.cut (P.rows slim edge final)

structure JunctionRimExit {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometryWithoutCharts choice zero) (slim : SlimCutExit P)
    (edge : EdgeCutExit P) (final : CircleCutExit P)
    (faces : JunctionFaceExit P slim edge final) where
  facts : JunctionRimFacts P.A P.cut (P.rows slim edge final)
  corners : CornerCutFacts faces.facts facts

def ClosedStageGeometryWithoutCharts.geometry {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometryWithoutCharts choice zero) (slim : SlimCutExit P)
    (edge : EdgeCutExit P) (final : CircleCutExit P)
    (faces : JunctionFaceExit P slim edge final)
    (rims : JunctionRimExit P slim edge final faces) :
    CutGeometry P.A P.cut where
  rows := P.rows slim edge final
  cover := final.cover
  faces := faces.facts
  rims := rims.facts
  corners := rims.corners

structure ClosedGeometricExportsWithoutCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S) where
  choice : ClosedCutChoice S B
  zero : ZeroDomainExit S
  stages : ClosedStageGeometryWithoutCharts choice zero
  slim : SlimCutExit stages
  edge : EdgeCutExit stages
  remainder : CircleCutExit stages
  faces : JunctionFaceExit stages slim edge remainder
  rims : JunctionRimExit stages slim edge remainder faces

end DifferentialGeometry.Geometry.Collapse
