module

public import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsLink
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows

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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_rows_link_at_cut_of_geometric_exports_of_stageRowsLink {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (hJ1 : ∀ (A : SmoothDecompositionGeometry W (BoundaryTori.empty W)) (D : CutChoice A),
      CutGeometry A D →
      ∃ Rw : Rows W (BoundaryTori.empty W), RowsDecompositionLink A D Rw)
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (G : ClosedGeometricExports S B) :
    ∃ Rw : Rows W (BoundaryTori.empty W), ClosedRowsLinkAt S B G.choice Rw := by
  obtain ⟨Rw, L⟩ := hJ1 G.stages.A G.stages.cut
    (G.stages.geometry G.slim G.edge G.remainder G.faces G.rims)
  have hz : ZeroLink M.ψ.toEquiv Rw.zero S.zeroDomain S.zeroInnerBall S.zeroOuterBall
      S.zero := by
    exact Eq.mpr (congrArg (fun z => ZeroLink M.ψ.toEquiv z S.zeroDomain
      S.zeroInnerBall S.zeroOuterBall S.zero) L.zeroSlim.zero_eq) G.zero.link
  have hslim := slimLink_of_stage L.zeroSlim G.stages.slim_ident G.stages.cut_D₃
    G.stages.comp G.stages.comp_eq
  have hedge := edgeLinkU_of_stage L.edge G.stages.edge_ident G.stages.edge_height
    G.stages.cut_edgeOpen G.stages.edge_level G.stages.cut_C₂ G.choice.edgeBaseOpen_sub
    G.edge.edgeSet_eq
  have hSset := slimSetW_of_stage (D := G.stages.cut) G.stages.slim_ident G.stages.cut_D₃
  have hEset := (edgeSetU_of_stage (D := G.stages.cut) G.stages.edge_ident
    G.stages.edge_height G.stages.edge_level G.stages.cut_C₂).trans
    (congrArg _ G.edge.edgeSet_eq.symm)
  have hzσ : ∃ σ : Fin G.stages.A.zero.count ≃ S.ZeroCentreIndex, ∀ i,
      range (G.stages.A.zero.piece i).map = M.ψ '' S.zeroDomain (σ i) := by
    obtain ⟨σ, hσ⟩ := G.zero.link
    exact ⟨σ, fun i => (hσ i).1⟩
  have hreg := regionsLink_of_stage (M₁c := S.chain.toStageChainWithPlanes.outsideZeroUnionInterior) M.ψ L.regions
    hzσ hSset hEset rfl G.choice.M₂_eq G.choice.M₃_eq
  have hM3 : G.choice.M₃ = S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' G.choice.C₁ := by
    have h1 : M.ψ '' G.choice.M₃ = M.ψ '' (S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' G.choice.C₁) := by
      have hD3 : G.stages.cut.M₃ = M.ψ '' G.choice.M₃ :=
        L.regions.regionM3_eq.symm.trans hreg.2.2
      have hcr : G.stages.cut.circleRegion =
          M.ψ '' (S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' G.choice.C₁) := by
        rw [← G.stages.cut_C₁]
        exact stageSet G.stages.circle_ident G.stages.cut.C₁
      exact hD3.symm.trans (G.remainder.facts.saturation.trans hcr)
    exact M.ψ.toEquiv.injective.image_injective h1
  exact ⟨Rw, ⟨hz, hslim, hedge,
    circleLink_of_stage L.circle G.stages.circle_ident G.stages.cut_circleOpen
      G.stages.cut_C₁ hM3, hreg⟩⟩

theorem closed_rows_of_chain_outputs_of_stageRowsLink {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (hJ1 : ∀ (A : SmoothDecompositionGeometry W (BoundaryTori.empty W)) (D : CutChoice A),
      CutGeometry A D →
      ∃ Rw : Rows W (BoundaryTori.empty W), RowsDecompositionLink A D Rw)
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (G : ClosedGeometricExports S B) :
    ∃ Rw : Rows W (BoundaryTori.empty W), closedRowsLink S B Rw := by
  obtain ⟨Rw, L⟩ := exists_rows_link_at_cut_of_geometric_exports_of_stageRowsLink hJ1 S B G
  exact ⟨Rw, G.choice, L⟩

theorem exists_rows_link_of_geometricExports {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (G : ClosedGeometricExports S B) :
    ∃ Rw : Rows W (BoundaryTori.empty W), ClosedRowsLinkAt S B G.choice Rw :=
  exists_rows_link_at_cut_of_geometric_exports_of_stageRowsLink
    (fun A D H => rows_of_smooth_stage_geometry74 A D H) S B G

theorem closed_rows_of_chain_outputs {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (G : ClosedGeometricExports S B) :
    ∃ Rw : Rows W (BoundaryTori.empty W), closedRowsLink S B Rw :=
  closed_rows_of_chain_outputs_of_stageRowsLink
    (fun A D H => rows_of_smooth_stage_geometry74 A D H) S B G

theorem closed_strongCertificate_of_exports {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (G : ClosedGeometricExports S B) :
    Nonempty (StrongCertificate W (BoundaryTori.empty W)) := by
  obtain ⟨Rw, -⟩ := exists_rows_link_of_geometricExports S B G
  exact exists_strongCertificate_of_rows Rw

structure ClosedExitsOver {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    (choice : ClosedCutChoice S B) where
  zero : ZeroDomainExit S
  stages : ClosedStageGeometry choice zero
  slim : SlimCutExitWithCharts stages
  edge : EdgeCutExitWithCharts stages
  remainder : CircleCutExitWithCharts stages
  faces : JunctionFaceExitWithCharts stages slim edge remainder
  rims : JunctionRimExitWithCharts stages slim edge remainder faces

def ClosedExitsOver.toExports {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} (O : ClosedExitsOver choice) :
    ClosedGeometricExports S B :=
  ⟨choice, O.zero, O.stages, O.slim, O.edge, O.remainder, O.faces, O.rims⟩

structure RemainingRowExits {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (D : ClosedCutChoice S B) : Prop where
  exits : ClosedCutDecompositionFacts D → Nonempty (ClosedExitsOver D)

theorem closed_geometric_exports_of_rows {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (D : ClosedCutChoice S B) (Htail : ClosedCutDecompositionFacts D)
    (Hrows : RemainingRowExits S B D) :
    ∃ G : ClosedGeometricExports S B, G.choice = D := by
  obtain ⟨O⟩ := Hrows.exits Htail
  exact ⟨O.toExports, rfl⟩

theorem closed_rows_of_rows {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (D : ClosedCutChoice S B) (Htail : ClosedCutDecompositionFacts D)
    (Hrows : RemainingRowExits S B D) :
    ∃ Rw : Rows W (BoundaryTori.empty W), closedRowsLink S B Rw := by
  obtain ⟨G, -⟩ := closed_geometric_exports_of_rows S B D Htail Hrows
  exact closed_rows_of_chain_outputs S B G

end DifferentialGeometry.Geometry.Collapse
