module

public import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows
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

theorem exists_rows_link_at_choice_of_geometric_exports {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (G : ClosedGeometricExportsWithoutCharts S B) :
    ∃ Rw : Rows W (BoundaryTori.empty W), ClosedRowsLinkAtChoice S B G.choice Rw :=
  exists_rows_link_of_geometricExports_of_stageRowsLink
    (fun A D H => rows_of_smooth_stage_geometry74 A D H) S B G

theorem closed_rows_of_chain_outputs74 {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (G : ClosedGeometricExportsWithoutCharts S B) :
    ∃ Rw : Rows W (BoundaryTori.empty W), ClosedRowsLink S B Rw :=
  closed_rows_of_chain_outputs74_of_assembler
    (fun A D H => rows_of_smooth_stage_geometry74 A D H) S B G

theorem closed_rows_of_remaining_row_exits {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (N : ClosedRowsNumerics S) (Htail : ClosedCutDecompositionFactsForAllChoices S B)
    (Hrows : RemainingRowExitsForAllChoices S B) :
    ∃ Rw : Rows W (BoundaryTori.empty W), ClosedRowsLink S B Rw :=
  closed_rows_of_stage_rows_link (fun A D H => rows_of_smooth_stage_geometry74 A D H) S B N
    Htail Hrows

end DifferentialGeometry.Geometry.Collapse
