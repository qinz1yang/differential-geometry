module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromExportsAndLinks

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

structure ClosedRowsNumerics {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) : Prop where
  eps_lt : εr < 1 / 2
  qe_le : R.later.err.co.qe ≤ 1 / 2
  gamma_nonneg : 0 ≤ R.later.circle.γ
  gamma_le : R.later.circle.γ ≤ 3 / 4
  e_le : R.later.err.co.e₀ ≤ 1 / 1000
  strategy_below : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K))
  nb_eq : T.Nb = maxNb
  cw_eq : T.cw = maxCw

structure ClosedCutDecompositionFacts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    (D : ClosedCutChoice S B) : Prop where
  edge_compact : IsCompact D.edgeSet
  remainder_compact : IsCompact D.M₃
  M₂_eq : D.M₂ = D.edgeSet ∪ D.M₃
  cover : S.chain.zeroUnion ∪ D.slimSet ∪ D.edgeSet ∪ D.M₃ = univ
  zero_slim : Disjoint (interior S.chain.zeroUnion) (interior D.slimSet)
  zero_edge : Disjoint (interior S.chain.zeroUnion) (interior D.edgeSet)
  zero_remainder : Disjoint (interior S.chain.zeroUnion) (interior D.M₃)
  slim_edge : Disjoint (interior D.slimSet) (interior D.edgeSet)
  slim_remainder : Disjoint (interior D.slimSet) (interior D.M₃)
  edge_remainder : Disjoint (interior D.edgeSet) (interior D.M₃)

structure ClosedCutDecompositionFactsForAllChoices {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S) : Prop where
  facts : ∀ D : ClosedCutChoice S B, ClosedCutDecompositionFacts D

structure ClosedExitsOverWithoutCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    (choice : ClosedCutChoice S B) where
  zero : ZeroDomainExit S
  stages : ClosedStageGeometryWithoutCharts choice zero
  slim : SlimCutExit stages
  edge : EdgeCutExit stages
  remainder : CircleCutExit stages
  faces : JunctionFaceExit stages slim edge remainder
  rims : JunctionRimExit stages slim edge remainder faces

def ClosedExitsOverWithoutCharts.toExports {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} (O : ClosedExitsOverWithoutCharts choice) :
    ClosedGeometricExportsWithoutCharts S B :=
  ⟨choice, O.zero, O.stages, O.slim, O.edge, O.remainder, O.faces, O.rims⟩

structure RemainingRowExitsForAllChoices {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S) : Prop where
  exits : ∀ D : ClosedCutChoice S B, ClosedCutDecompositionFacts D → Nonempty (ClosedExitsOverWithoutCharts D)

theorem closed_geometric_exports_without_charts_of_rows {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (N : ClosedRowsNumerics S) (Htail : ClosedCutDecompositionFactsForAllChoices S B)
    (Hrows : RemainingRowExitsForAllChoices S B) : Nonempty (ClosedGeometricExportsWithoutCharts S B) := by
  exact (exists_closedCutChoice S B N.eps_lt N.qe_le N.gamma_nonneg N.gamma_le).elim
    fun D _ => (Hrows.exits D (Htail.facts D)).map ClosedExitsOverWithoutCharts.toExports

theorem closed_rows_of_stage_rows_link {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (hJ1 : ∀ (A : SmoothDecompositionGeometry W (BoundaryTori.empty W)) (D : CutChoice A),
      CutGeometry A D →
      ∃ Rw : Rows W (BoundaryTori.empty W), RowsDecompositionLink A D Rw)
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (N : ClosedRowsNumerics S) (Htail : ClosedCutDecompositionFactsForAllChoices S B)
    (Hrows : RemainingRowExitsForAllChoices S B) :
    ∃ Rw : Rows W (BoundaryTori.empty W), ClosedRowsLink S B Rw := by
  exact (closed_geometric_exports_without_charts_of_rows S B N Htail Hrows).elim
    fun G => closed_rows_of_chain_outputs74_of_assembler hJ1 S B G

end DifferentialGeometry.Geometry.Collapse
