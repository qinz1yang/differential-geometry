module

public import DifferentialGeometry.Geometry.Collapse.ClosedStageExports
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Closed

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_rows_link_of_geometricExports_of_stageRowsLink {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (hJ1 : ∀ (A : SmoothDecompositionGeometry W (Geometrization.GraphPresentation.BoundaryTori.empty W)) (D : CutChoice A),
      CutGeometry A D →
      ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W), RowsDecompositionLink A D Rw)
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (G : ClosedGeometricExportsWithoutCharts S) :
    ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W), ClosedRowsLinkAtChoice S G.choice Rw := by
  obtain ⟨Rw, L⟩ := hJ1 G.stages.A G.stages.cut
    (G.stages.geometry G.slim G.edge G.remainder G.faces G.rims)
  have hz : ZeroLink M.ψ.toEquiv Rw.zero S.zeroDomain S.zeroInnerBall S.zeroOuterBall
      S.zero :=
    L.zeroSlim.zero_eq.symm ▸ G.zero.link
  have hslim := slimLink_of_stage L.zeroSlim G.stages.slim_ident G.stages.cut_D₃
    G.stages.comp G.stages.comp_eq
  have hedge := edgeLink_of_stage L.edge G.stages.edge_ident G.stages.edge_height
    G.stages.cut_edgeOpen G.stages.edge_level G.stages.cut_C₂ G.choice.edgeBaseOpen_sub
    G.edge.edgeSet_eq
  have hSset := slimSetW_of_stage (D := G.stages.cut) G.stages.slim_ident G.stages.cut_D₃
  have hEset := (edgeSetW_of_stage (D := G.stages.cut) G.stages.edge_ident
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
        L.regions.edgeExcisedRegion_eq.symm.trans hreg.2.2
      have hcr : G.stages.cut.circleRegion =
          M.ψ '' (S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' G.choice.C₁) :=
        (stageSet G.stages.circle_ident G.stages.cut.C₁).trans
          (congrArg (fun C => M.ψ '' (S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' C))
            G.stages.cut_C₁)
      exact hD3.symm.trans (G.remainder.facts.saturation.trans hcr)
    exact M.ψ.toEquiv.injective.image_injective h1
  exact ⟨Rw, ⟨hz, hslim, hedge,
    circleLink_of_stage L.circle G.stages.circle_ident G.stages.cut_circleOpen
      G.stages.cut_C₁ hM3, hreg⟩⟩

theorem closed_rows_of_chain_outputs74_of_assembler {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (hJ1 : ∀ (A : SmoothDecompositionGeometry W (Geometrization.GraphPresentation.BoundaryTori.empty W)) (D : CutChoice A),
      CutGeometry A D →
      ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W), RowsDecompositionLink A D Rw)
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (G : ClosedGeometricExportsWithoutCharts S) :
    ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W), ClosedRowsLink S Rw := by
  obtain ⟨Rw, L⟩ := exists_rows_link_of_geometricExports_of_stageRowsLink hJ1 S G
  exact ⟨Rw, L.link⟩

theorem closed_strongCertificate_of_exports74_of_assembler {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (hJ1 : ∀ (A : SmoothDecompositionGeometry W (Geometrization.GraphPresentation.BoundaryTori.empty W)) (D : CutChoice A),
      CutGeometry A D →
      ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W), RowsDecompositionLink A D Rw)
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (G : ClosedGeometricExportsWithoutCharts S) :
    Nonempty (StrongCertificate W (Geometrization.GraphPresentation.BoundaryTori.empty W)) := by
  obtain ⟨Rw, -⟩ := exists_rows_link_of_geometricExports_of_stageRowsLink hJ1 S G
  exact exists_strongCertificate_of_rows Rw

end DifferentialGeometry.Geometry.Collapse
