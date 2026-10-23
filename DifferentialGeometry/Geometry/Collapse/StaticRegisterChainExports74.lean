import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCusp74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsLink74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FC39StageGeometryH74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

abbrev ClosedBlock74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) : Type :=
  BlockSpace (fun _ : CGPTag S.F.family.toLocalChartPacketsC14.toLocalChartFamily
    S.F.family.toLocalChartPacketsC14.zero => ℝ²)

abbrev assembleStages74 {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    (M : ClosedModel W g) (Zr : ZeroDomains W) (sl : SlimStage74 W) (ed : EdgeStage74 W)
    (ci : StageProj74 W 2) : SmoothStageGeometry74 W (BoundaryTori.empty W) where
  zero := Zr
  cusp := M.cusp_R74
  slim := sl
  edge := ed
  circle := ci

structure ZSP02SmoothExit74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) where
  rows : ZeroDomains W
  link : ZeroLink_LND74 M.ψ.toEquiv rows S.zeroDom74 S.zeroInner74 S.zeroOuter74 S.zeroUV74

structure ClosedStageGeometry74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    (choice : ClosedCutChoice74 S B) (zero : ZSP02SmoothExit74 S) where
  slim : SlimStage74 W
  edge : EdgeStage74 W
  circle : StageProj74 W 2
  ιslim : slim.Base → ClosedBlock74 S
  ιedge : edge.Base → ClosedBlock74 S
  ιcircle : circle.Base → ClosedBlock74 S
  slim_ident : StageIdent_LND74 M.ψ.toEquiv slim.toStageProj74 S.chain.slimMap_ZSP35 ιslim
  edge_ident : StageIdent_LND74 M.ψ.toEquiv edge.toStageProj74
    (S.chain.toGaf02ChainE.cutQ_R74 1) ιedge
  circle_ident : StageIdent_LND74 M.ψ.toEquiv circle (S.chain.toGaf02ChainE.cutQ_R74 0) ιcircle
  slim_C₃ : ιslim '' slim.C₃ = S.chain.slimC3_ZSP35
  slim_slab : ιslim '' slim.slabImage = S.chain.toChain.slimSlabImage_ZSP35
  slim_faces : ιslim '' slim.facePoints = S.chain.slimFacePoints_ZSP35
  edge_height : ∀ x : edge.parent,
    edge.height x = S.toE_RGC.toRowsSource_RGC.height (M.ψ.symm x)
  edge_level : edge.level = R.edgeLevel_R74
  cut : StageCutChoice74 (assembleStages74 M zero.rows slim edge circle)
  cut_K₃ : ιslim '' cut.K₃ = choice.K₃.carrier
  cut_D₃ : ιslim '' cut.D₃ = choice.D₃.carrier
  cut_C₂ : ιedge '' cut.C₂ = choice.C₂
  cut_C₁ : ιcircle '' cut.C₁ = choice.C₁
  cut_edgeOpen : ιedge '' (cut.edgeBaseOpen : Set _) = choice.edgeBaseOpen
  cut_circleOpen : ιcircle '' (cut.circleBaseOpen : Set _) = choice.circleBaseOpen
  comp : ActualComponent cut.D₃ ≃ ActualComponent choice.D₃.carrier
  comp_eq : ∀ c, ιslim '' c.1 = (comp c).1

abbrev ClosedStageGeometry74.A {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZSP02SmoothExit74 S}
    (P : ClosedStageGeometry74 choice zero) : SmoothStageGeometry74 W (BoundaryTori.empty W) :=
  assembleStages74 M zero.rows P.slim P.edge P.circle

structure ZSP04SmoothExit74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZSP02SmoothExit74 S}
    (P : ClosedStageGeometry74 choice zero) where
  pieces : SlimCutPieces74 P.A P.cut

structure EDP04WholeDiskExit74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZSP02SmoothExit74 S}
    (P : ClosedStageGeometry74 choice zero) where
  facts : EdgeCutFacts74 P.A P.cut
  models : EdgeComponentModels (edgeBundle74 P.A P.cut facts)
  edgeSet_eq : choice.edgeSet = S.chain.toGaf02ChainE.cutQ_R74 1 ⁻¹' choice.C₂ ∩
    {p | S.toE_RGC.toRowsSource_RGC.height p ≤ R.edgeLevel_R74}

structure FDC03ActualRemainder74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZSP02SmoothExit74 S}
    (P : ClosedStageGeometry74 choice zero) where
  facts : CircleCutFacts74 P.A P.cut
  cover : CutCoverFacts74 P.A P.cut

def ClosedStageGeometry74.rows {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZSP02SmoothExit74 S}
    (P : ClosedStageGeometry74 choice zero) (slim : ZSP04SmoothExit74 P)
    (edge : EDP04WholeDiskExit74 P) (final : FDC03ActualRemainder74 P) :
    StageCutRows74 P.A P.cut where
  slim := slim.pieces
  edgeFacts := edge.facts
  circleFacts := final.facts
  edgeModels := edge.models

structure EDP05HorizontalExit74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZSP02SmoothExit74 S}
    (P : ClosedStageGeometry74 choice zero) (slim : ZSP04SmoothExit74 P)
    (edge : EDP04WholeDiskExit74 P) (final : FDC03ActualRemainder74 P) where
  facts : JunctionFaceFacts74 P.A P.cut (P.rows slim edge final)

structure EDP06CircleAgreement74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZSP02SmoothExit74 S}
    (P : ClosedStageGeometry74 choice zero) (slim : ZSP04SmoothExit74 P)
    (edge : EDP04WholeDiskExit74 P) (final : FDC03ActualRemainder74 P)
    (faces : EDP05HorizontalExit74 P slim edge final) where
  facts : JunctionRimFacts74 P.A P.cut (P.rows slim edge final)
  corners : CornerCutFacts74 faces.facts facts

def ClosedStageGeometry74.geometry {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZSP02SmoothExit74 S}
    (P : ClosedStageGeometry74 choice zero) (slim : ZSP04SmoothExit74 P)
    (edge : EDP04WholeDiskExit74 P) (final : FDC03ActualRemainder74 P)
    (faces : EDP05HorizontalExit74 P slim edge final)
    (rims : EDP06CircleAgreement74 P slim edge final faces) :
    StageCutGeometry74 P.A P.cut where
  rows := P.rows slim edge final
  cover := final.cover
  faces := faces.facts
  rims := rims.facts
  corners := rims.corners

structure ClosedGeometricExports74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S) where
  choice : ClosedCutChoice74 S B
  zero : ZSP02SmoothExit74 S
  stages : ClosedStageGeometry74 choice zero
  slim : ZSP04SmoothExit74 stages
  edge : EDP04WholeDiskExit74 stages
  final : FDC03ActualRemainder74 stages
  faces : EDP05HorizontalExit74 stages slim edge final
  rims : EDP06CircleAgreement74 stages slim edge final faces

end DifferentialGeometry.Geometry.Collapse
