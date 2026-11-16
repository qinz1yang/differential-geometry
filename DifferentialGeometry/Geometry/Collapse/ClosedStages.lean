module

public import DifferentialGeometry.Geometry.Collapse.CircleStageProjection
public import DifferentialGeometry.Geometry.Collapse.EdgeStageProjection
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCut
public import DifferentialGeometry.Geometry.Collapse.SlimStage
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SubmersionRestriction

@[expose] public section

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

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

def slimBsOpens (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    TopologicalSpace.Opens ↥(S.chain.toChain.finalBase 2) :=
  ⟨Subtype.val ⁻¹' slimRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas,
    (isOpen_slimRatio _).preimage continuous_subtype_val⟩

def circleBsOpens (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    TopologicalSpace.Opens ↥(S.chain.toChain.finalBase 0) :=
  ⟨Subtype.val ⁻¹' circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas,
    (isOpen_circleRatio _).preimage continuous_subtype_val⟩

def slimι (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    S.slimBsOpens → S.blockSpace :=
  fun b => ((b : ↥(S.chain.toChain.finalBase 2)) : S.blockSpace)

def circleι (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    S.circleBsOpens → S.blockSpace :=
  fun b => ((b : ↥(S.chain.toChain.finalBase 0)) : S.blockSpace)

theorem slimι_isEmbedding (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    Topology.IsEmbedding S.slimι :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

theorem circleι_isEmbedding (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    Topology.IsEmbedding S.circleι :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

theorem range_slimι (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    range S.slimι = S.chain.slimBs := by
  ext w
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.1.2, b.2⟩
  · rintro ⟨hW, hR⟩
    exact ⟨⟨⟨w, hW⟩, hR⟩, rfl⟩

theorem range_circleι (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    range S.circleι =
      circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas ∩
      S.chain.toChain.finalBase 0 := by
  ext w
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.2, b.1.2⟩
  · rintro ⟨hR, hW⟩
    exact ⟨⟨⟨w, hW⟩, hR⟩, rfl⟩

def slimStage (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (A : SmoothStageBases S) :
    SlimSubmersion W :=
  { (S.slimStageProj A).restrictStage S.slimBsOpens with
    C₃ := S.slimι ⁻¹' S.chain.slimC3
    slabImage := S.slimι ⁻¹' S.chain.toChain.slimSlabImage
    facePoints := S.slimι ⁻¹' S.chain.slimFacePoints }

def circleStage (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (A : SmoothStageBases S) :
    SmoothSubmersion W 2 :=
  (S.circleStageProjection A).restrictStage S.circleBsOpens

theorem slimStage_ident (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) :
    StageIdent M.ψ.toEquiv (S.slimStage A).toSmoothSubmersion S.chain.slimMap
      S.slimι := by
  refine stageIdent_restrict (S.slimStageProj_ident A) S.slimBsOpens ?_
  rintro p ⟨b, hb, hbp⟩
  have hp : S.chain.slimMap p ∈ S.chain.slimBs := by
    rw [← hbp]
    exact ⟨b.2, hb⟩
  obtain ⟨i, hY, -⟩ := S.chain.slim_chart_local hp
  exact ⟨i, hY⟩

theorem edgeStage_ident (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) :
    StageIdentU M.ψ.toEquiv (S.edgeStageProjection A).toSmoothSubmersion
      (S.chain.toStageChainWithPlanes.cutQ 1)
      (fun b : ↥(S.chain.toChain.finalBase 1) => (b : S.blockSpace))
      (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1) where
  emb := Topology.IsEmbedding.subtypeVal
  proj_eq := fun _ => rfl
  parent_eq := rfl

theorem circleStage_identU (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) :
    StageIdentU M.ψ.toEquiv (S.circleStageProjection A) (S.chain.toStageChainWithPlanes.cutQ 0)
      (fun b : ↥(S.chain.toChain.finalBase 0) => (b : S.blockSpace))
      (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 0) where
  emb := Topology.IsEmbedding.subtypeVal
  proj_eq := fun _ => rfl
  parent_eq := rfl

theorem circleStage_ident (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hεr : εr < 1 / 2) :
    StageIdent M.ψ.toEquiv (S.circleStage A) (S.chain.toStageChainWithPlanes.cutQ 0)
      S.circleι := by
  refine stageIdent_restrict (S.circleStage_identU A) S.circleBsOpens ?_
  rintro p ⟨b, hb, hbp⟩
  refine (S.goodCut_circleSource B hT hεr).2 ?_
  change S.chain.toStageChainWithPlanes.cutQ 0 p ∈ (S.goodCut B hT hεr).circleBaseOpen
  rw [(S.goodCut_bases B hT hεr).2.2, ← hbp]
  exact ⟨hb, b.2⟩

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
