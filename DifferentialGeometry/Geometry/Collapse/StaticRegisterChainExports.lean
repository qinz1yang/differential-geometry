module

public import DifferentialGeometry.Geometry.Collapse.ClosedStageExports
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage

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

structure ClosedStageGeometry {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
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
  edge_ident : StageIdentU M.ψ.toEquiv edge.toSmoothSubmersion
    (S.chain.toStageChainWithPlanes.cutQ 1) ιedge
    (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1)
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

abbrev ClosedStageGeometry.A {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) : SmoothDecompositionGeometry W (BoundaryTori.empty W) :=
  assembleStages M zero.rows P.slim P.edge P.circle

structure SlimCutExitWithCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) where
  pieces : SlimCutPieces P.A P.cut

structure EdgeCutExitWithCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) where
  facts : EdgeCutFacts P.A P.cut
  models : EdgeComponentModels (edgeBundleOfCut P.A P.cut facts)
  edgeSet_eq : choice.edgeSet =
    gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1 ∩
      (S.chain.toStageChainWithPlanes.cutQ 1 ⁻¹' choice.C₂ ∩
        {p | S.toE.toRowsSource.height p ≤ R.edgeLevel})

structure CircleCutExitWithCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) where
  facts : CircleCutFacts P.A P.cut
  cover : CutCoverFacts P.A P.cut

def ClosedStageGeometry.rows {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) (slim : SlimCutExitWithCharts P)
    (edge : EdgeCutExitWithCharts P) (final : CircleCutExitWithCharts P) :
    CutRows P.A P.cut where
  slim := slim.pieces
  edgeFacts := edge.facts
  circleFacts := final.facts
  edgeModels := edge.models

structure JunctionFaceExitWithCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) (slim : SlimCutExitWithCharts P)
    (edge : EdgeCutExitWithCharts P) (final : CircleCutExitWithCharts P) where
  facts : JunctionFaceFacts P.A P.cut (P.rows slim edge final)

structure JunctionRimExitWithCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) (slim : SlimCutExitWithCharts P)
    (edge : EdgeCutExitWithCharts P) (final : CircleCutExitWithCharts P)
    (faces : JunctionFaceExitWithCharts P slim edge final) where
  facts : JunctionRimFacts P.A P.cut (P.rows slim edge final)
  corners : CornerCutFacts faces.facts facts

def ClosedStageGeometry.geometry {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    (P : ClosedStageGeometry choice zero) (slim : SlimCutExitWithCharts P)
    (edge : EdgeCutExitWithCharts P) (final : CircleCutExitWithCharts P)
    (faces : JunctionFaceExitWithCharts P slim edge final)
    (rims : JunctionRimExitWithCharts P slim edge final faces) :
    CutGeometry P.A P.cut where
  rows := P.rows slim edge final
  cover := final.cover
  faces := faces.facts
  rims := rims.facts
  corners := rims.corners

structure ClosedGeometricExports {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S) where
  choice : ClosedCutChoice S B
  zero : ZeroDomainExit S
  stages : ClosedStageGeometry choice zero
  slim : SlimCutExitWithCharts stages
  edge : EdgeCutExitWithCharts stages
  remainder : CircleCutExitWithCharts stages
  faces : JunctionFaceExitWithCharts stages slim edge remainder
  rims : JunctionRimExitWithCharts stages slim edge remainder faces

end DifferentialGeometry.Geometry.Collapse

section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz)

theorem frontier_zeroUnion_eq (hεr : εr < 1 / 2) :
    frontier S.chain.zeroUnion = ⋃ k : S.ZeroCentreIndex, frontier (S.zeroDomain k) := by
  have hcl : ∀ k : S.ZeroCentreIndex, IsClosed (S.zeroDomain k) := fun k =>
    (S.chain.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  exact (frontier_iUnion_of_finite_disjoint_isClosed (fun k : S.ZeroCentreIndex => S.zeroDomain k) hcl
    (fun k k' hkk => S.chain.toStageChainWithPlanes.disjoint hεr hkk)).2

theorem exists_zeroFace_of_frontier (hεr : εr < 1 / 2) (zero : ZeroDomainExit S)
    {x : M.X}
    (hx : x ∈ frontier S.chain.zeroUnion) :
    ∃ (i : Fin zero.rows.count) (Fm : ModelBoundaryFace (zero.rows.piece i)),
      M.ψ x ∈ (zero.rows.piece i).map '' Fm.1 := by
  obtain ⟨σ, hσ⟩ := zero.link
  rw [S.frontier_zeroUnion_eq hεr] at hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  have hbd : pieceBoundary (zero.rows.piece (σ.symm k)) = M.ψ '' frontier (S.zeroDomain k) := by
    have h := (hσ (σ.symm k)).2.1
    rw [σ.apply_symm_apply] at h
    exact h
  have hxb : M.ψ x ∈ pieceBoundary (zero.rows.piece (σ.symm k)) := by
    rw [hbd]
    exact ⟨x, hk, rfl⟩
  obtain ⟨p, hp, hpx⟩ := hxb
  exact ⟨σ.symm k, Component.of hp, p, mem_connectedComponentIn hp, hpx⟩

theorem frontier_of_zeroFace (hεr : εr < 1 / 2) (zero : ZeroDomainExit S)
    (i : Fin zero.rows.count) (Fm : ModelBoundaryFace (zero.rows.piece i)) {x : M.X}
    (hx : M.ψ x ∈ (zero.rows.piece i).map '' Fm.1) :
    x ∈ frontier S.chain.zeroUnion := by
  obtain ⟨σ, hσ⟩ := zero.link
  rw [S.frontier_zeroUnion_eq hεr]
  obtain ⟨p, hp, hpx⟩ := hx
  have hpb : (zero.rows.piece i).map p ∈ pieceBoundary (zero.rows.piece i) :=
    ⟨p, Fm.subset hp, rfl⟩
  rw [(hσ i).2.1] at hpb
  obtain ⟨y, hy, hyp⟩ := hpb
  rw [hpx] at hyp
  rw [← M.ψ.injective hyp]
  exact mem_iUnion.2 ⟨σ i, hy⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

end
