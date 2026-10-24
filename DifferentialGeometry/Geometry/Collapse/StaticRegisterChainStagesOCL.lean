import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCircleStageRecord74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeStageRecord74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCutOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimStageOCL
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageRestrictOCL

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

def slimBsOpens (S : ClosedChainEZRowsSource K R M δ εr Λz) :
    TopologicalSpace.Opens ↥(S.chain.toChain.finalBase 2) :=
  ⟨Subtype.val ⁻¹' gaf07SlimRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets,
    (isOpen_gaf07SlimRatio _).preimage continuous_subtype_val⟩

def circleBsOpens (S : ClosedChainEZRowsSource K R M δ εr Λz) :
    TopologicalSpace.Opens ↥(S.chain.toChain.finalBase 0) :=
  ⟨Subtype.val ⁻¹' gaf07CircleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets,
    (isOpen_gaf07CircleRatio _).preimage continuous_subtype_val⟩

def slimι (S : ClosedChainEZRowsSource K R M δ εr Λz) :
    S.slimBsOpens → S.blockSpace :=
  fun b => ((b : ↥(S.chain.toChain.finalBase 2)) : S.blockSpace)

def circleι (S : ClosedChainEZRowsSource K R M δ εr Λz) :
    S.circleBsOpens → S.blockSpace :=
  fun b => ((b : ↥(S.chain.toChain.finalBase 0)) : S.blockSpace)

theorem slimι_isEmbedding (S : ClosedChainEZRowsSource K R M δ εr Λz) :
    Topology.IsEmbedding S.slimι :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

theorem circleι_isEmbedding (S : ClosedChainEZRowsSource K R M δ εr Λz) :
    Topology.IsEmbedding S.circleι :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

theorem range_slimι (S : ClosedChainEZRowsSource K R M δ εr Λz) :
    range S.slimι = S.chain.slimBs := by
  ext w
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.1.2, b.2⟩
  · rintro ⟨hW, hR⟩
    exact ⟨⟨⟨w, hW⟩, hR⟩, rfl⟩

theorem range_circleι (S : ClosedChainEZRowsSource K R M δ εr Λz) :
    range S.circleι =
      gaf07CircleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets ∩
      S.chain.toChain.finalBase 0 := by
  ext w
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.2, b.1.2⟩
  · rintro ⟨hR, hW⟩
    exact ⟨⟨⟨w, hW⟩, hR⟩, rfl⟩

def slimStage (S : ClosedChainEZRowsSource K R M δ εr Λz) (A : SmoothStageBases74 S) :
    SlimStage74 W :=
  { (S.slimStageProj A).restrictStage S.slimBsOpens with
    C₃ := S.slimι ⁻¹' S.chain.slimC3
    slabImage := S.slimι ⁻¹' S.chain.toChain.slimSlabImage
    facePoints := S.slimι ⁻¹' S.chain.slimFacePoints }

def circleStage (S : ClosedChainEZRowsSource K R M δ εr Λz) (A : SmoothStageBases74 S) :
    StageProj74 W 2 :=
  (S.circleStage74 A).restrictStage S.circleBsOpens

theorem slimStage_ident (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (A : SmoothStageBases74 S) :
    StageIdent M.ψ.toEquiv (S.slimStage A).toStageProj74 S.chain.slimMap
      S.slimι := by
  refine stageIdent_restrict (S.slimStageProj_ident A) S.slimBsOpens ?_
  rintro p ⟨b, hb, hbp⟩
  have hp : S.chain.slimMap p ∈ S.chain.slimBs := by
    rw [← hbp]
    exact ⟨b.2, hb⟩
  obtain ⟨i, hY, -⟩ := S.chain.slim_chart_local hp
  exact ⟨i, hY⟩

theorem edgeStage_ident (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (A : SmoothStageBases74 S) :
    StageIdentU M.ψ.toEquiv (S.edgeStage74 A).toStageProj74
      (S.chain.toGaf02ChainE.cutQ 1)
      (fun b : ↥(S.chain.toChain.finalBase 1) => (b : S.blockSpace))
      (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets 1) where
  emb := Topology.IsEmbedding.subtypeVal
  proj_eq := fun _ => rfl
  parent_eq := rfl

theorem circleStage74_identU (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (A : SmoothStageBases74 S) :
    StageIdentU M.ψ.toEquiv (S.circleStage74 A) (S.chain.toGaf02ChainE.cutQ 0)
      (fun b : ↥(S.chain.toChain.finalBase 0) => (b : S.blockSpace))
      (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets 0) where
  emb := Topology.IsEmbedding.subtypeVal
  proj_eq := fun _ => rfl
  parent_eq := rfl

theorem circleStage_ident (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (A : SmoothStageBases74 S) (B : ClosedBases74 S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hεr : εr < 1 / 2) :
    StageIdent M.ψ.toEquiv (S.circleStage A) (S.chain.toGaf02ChainE.cutQ 0)
      S.circleι := by
  refine stageIdent_restrict (S.circleStage74_identU A) S.circleBsOpens ?_
  rintro p ⟨b, hb, hbp⟩
  refine (S.goodCut_circleSource B hT hεr).2 ?_
  change S.chain.toGaf02ChainE.cutQ 0 p ∈ (S.goodCut B hT hεr).circleBaseOpen
  rw [(S.goodCut_bases B hT hεr).2.2, ← hbp]
  exact ⟨hb, b.2⟩

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
