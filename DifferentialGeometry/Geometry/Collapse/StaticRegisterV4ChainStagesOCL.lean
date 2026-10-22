import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainCircleStageRecord74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainEdgeStageRecord74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainGoodCutOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSlimStageOCL
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39StageRestrictOCL

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

def slimBsOpens_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    TopologicalSpace.Opens ↥(S.chain.toChain.finalBase_BAS 2) :=
  ⟨Subtype.val ⁻¹' gaf07SlimRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets,
    (isOpen_gaf07SlimRatio_ZSP35 _).preimage continuous_subtype_val⟩

def circleBsOpens_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    TopologicalSpace.Opens ↥(S.chain.toChain.finalBase_BAS 0) :=
  ⟨Subtype.val ⁻¹' gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets,
    (isOpen_gaf07CircleRatio_GAFC _).preimage continuous_subtype_val⟩

def slimι_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    S.slimBsOpens_OCL → S.blockSpace_R74 :=
  fun b => ((b : ↥(S.chain.toChain.finalBase_BAS 2)) : S.blockSpace_R74)

def circleι_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    S.circleBsOpens_OCL → S.blockSpace_R74 :=
  fun b => ((b : ↥(S.chain.toChain.finalBase_BAS 0)) : S.blockSpace_R74)

theorem slimι_isEmbedding_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    Topology.IsEmbedding S.slimι_OCL :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

theorem circleι_isEmbedding_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    Topology.IsEmbedding S.circleι_OCL :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

theorem range_slimι_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    range S.slimι_OCL = S.chain.slimBs_ZSP35 := by
  ext w
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.1.2, b.2⟩
  · rintro ⟨hW, hR⟩
    exact ⟨⟨⟨w, hW⟩, hR⟩, rfl⟩

theorem range_circleι_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    range S.circleι_OCL =
      gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets ∩
      S.chain.toChain.finalBase_BAS 0 := by
  ext w
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.2, b.1.2⟩
  · rintro ⟨hR, hW⟩
    exact ⟨⟨⟨w, hW⟩, hR⟩, rfl⟩

def slimStage_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (A : SmoothStageBases74 S) :
    SlimStage74 W :=
  { (S.slimStageProj_OCL A).restrictStage_OCL S.slimBsOpens_OCL with
    C₃ := S.slimι_OCL ⁻¹' S.chain.slimC3_ZSP35
    slabImage := S.slimι_OCL ⁻¹' S.chain.toChain.slimSlabImage_ZSP35
    facePoints := S.slimι_OCL ⁻¹' S.chain.slimFacePoints_ZSP35 }

def circleStage_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (A : SmoothStageBases74 S) :
    StageProj74 W 2 :=
  (S.circleStage74 A).restrictStage_OCL S.circleBsOpens_OCL

theorem slimStage_ident_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (A : SmoothStageBases74 S) :
    StageIdent_LND74 M.ψ.toEquiv (S.slimStage_OCL A).toStageProj74 S.chain.slimMap_ZSP35
      S.slimι_OCL := by
  refine stageIdent_restrict_OCL (S.slimStageProj_ident_OCL A) S.slimBsOpens_OCL ?_
  rintro p ⟨b, hb, hbp⟩
  have hp : S.chain.slimMap_ZSP35 p ∈ S.chain.slimBs_ZSP35 := by
    rw [← hbp]
    exact ⟨b.2, hb⟩
  obtain ⟨i, hY, -⟩ := S.chain.slim_chart_local_ZSP35 hp
  exact ⟨i, hY⟩

theorem edgeStage_ident_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (A : SmoothStageBases74 S) :
    StageIdentU_LND74 M.ψ.toEquiv (S.edgeStage74 A).toStageProj74
      (S.chain.toGaf02ChainE.cutQ_R74 1)
      (fun b : ↥(S.chain.toChain.finalBase_BAS 1) => (b : S.blockSpace_R74))
      (gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets 1) where
  emb := Topology.IsEmbedding.subtypeVal
  proj_eq := fun _ => rfl
  parent_eq := rfl

theorem circleStage74_identU_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (A : SmoothStageBases74 S) :
    StageIdentU_LND74 M.ψ.toEquiv (S.circleStage74 A) (S.chain.toGaf02ChainE.cutQ_R74 0)
      (fun b : ↥(S.chain.toChain.finalBase_BAS 0) => (b : S.blockSpace_R74))
      (gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets 0) where
  emb := Topology.IsEmbedding.subtypeVal
  proj_eq := fun _ => rfl
  parent_eq := rfl

theorem circleStage_ident_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (A : SmoothStageBases74 S) (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2) :
    StageIdent_LND74 M.ψ.toEquiv (S.circleStage_OCL A) (S.chain.toGaf02ChainE.cutQ_R74 0)
      S.circleι_OCL := by
  refine stageIdent_restrict_OCL (S.circleStage74_identU_OCL A) S.circleBsOpens_OCL ?_
  rintro p ⟨b, hb, hbp⟩
  refine (S.goodCut_circleSource_OCL B hT hεr).2 ?_
  change S.chain.toGaf02ChainE.cutQ_R74 0 p ∈ (S.goodCut_OCL B hT hεr).circleBaseOpen
  rw [(S.goodCut_bases_OCL B hT hεr).2.2, ← hbp]
  exact ⟨hb, b.2⟩

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
