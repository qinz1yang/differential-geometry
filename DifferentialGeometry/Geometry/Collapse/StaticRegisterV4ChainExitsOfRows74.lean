import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainExports74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainRowsOfExports74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure ClosedRowsNumericsAt74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) : Prop where
  eps_lt : εr < 1 / 2
  qe_le : R.later.err.co.qe ≤ 1 / 2
  gamma_nonneg : 0 ≤ R.later.circle.γ
  gamma_le : R.later.circle.γ ≤ 3 / 4
  e_le : R.later.err.co.e₀ ≤ 1 / 1000
  strategy_below : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K))
  nb_eq : T.Nb = maxNb_V4C
  cw_eq : T.cw = maxCw_V4C

structure ClosedFdcFacts74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    (D : ClosedCutChoice74 S B) : Prop where
  edge_compact : IsCompact D.edgeSet
  remainder_compact : IsCompact D.M₃
  M₂_eq : D.M₂ = D.edgeSet ∪ D.M₃
  cover : S.chain.zeroUnion_ZSP35 ∪ D.slimSet ∪ D.edgeSet ∪ D.M₃ = univ
  zero_slim : Disjoint (interior S.chain.zeroUnion_ZSP35) (interior D.slimSet)
  zero_edge : Disjoint (interior S.chain.zeroUnion_ZSP35) (interior D.edgeSet)
  zero_remainder : Disjoint (interior S.chain.zeroUnion_ZSP35) (interior D.M₃)
  slim_edge : Disjoint (interior D.slimSet) (interior D.edgeSet)
  slim_remainder : Disjoint (interior D.slimSet) (interior D.M₃)
  edge_remainder : Disjoint (interior D.edgeSet) (interior D.M₃)

structure ClosedFdcMemberFacts74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S) : Prop where
  facts : ∀ D : ClosedCutChoice74 S B, ClosedFdcFacts74 D

structure ClosedExitsOver74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    (choice : ClosedCutChoice74 S B) where
  zero : ZSP02SmoothExit74 S
  stages : ClosedStageGeometry74 choice zero
  slim : ZSP04SmoothExit74 stages
  edge : EDP04WholeDiskExit74 stages
  final : FDC03ActualRemainder74 stages
  faces : EDP05HorizontalExit74 stages slim edge final
  rims : EDP06CircleAgreement74 stages slim edge final faces

def ClosedExitsOver74.toExports {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} (O : ClosedExitsOver74 choice) :
    ClosedGeometricExports74 S B :=
  ⟨choice, O.zero, O.stages, O.slim, O.edge, O.final, O.faces, O.rims⟩

structure RemainingActualRowExits74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S) : Prop where
  exits : ∀ D : ClosedCutChoice74 S B, ClosedFdcFacts74 D → Nonempty (ClosedExitsOver74 D)

theorem closed_geometric_exports_of_rows74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (N : ClosedRowsNumericsAt74 S) (Htail : ClosedFdcMemberFacts74 S B)
    (Hrows : RemainingActualRowExits74 S B) : Nonempty (ClosedGeometricExports74 S B) := by
  exact (exists_closedCutChoice74 S B N.eps_lt N.qe_le N.gamma_nonneg N.gamma_le).elim
    fun D _ => (Hrows.exits D (Htail.facts D)).map ClosedExitsOver74.toExports

theorem closed_rows_of_rows74_of_assembler {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (hJ1 : ∀ (A : SmoothStageGeometry74 W (BoundaryTori.empty W)) (D : StageCutChoice74 A),
      StageCutGeometry74 A D →
      ∃ Rw : FC39RowsV2 W (BoundaryTori.empty W), StageRowsLink74 A D Rw)
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (N : ClosedRowsNumericsAt74 S) (Htail : ClosedFdcMemberFacts74 S B)
    (Hrows : RemainingActualRowExits74 S B) :
    ∃ Rw : FC39RowsV2 W (BoundaryTori.empty W), ClosedRowsLink S B Rw := by
  exact (closed_geometric_exports_of_rows74 S B N Htail Hrows).elim
    fun G => closed_rows_of_chain_outputs74_of_assembler hJ1 S B G

end DifferentialGeometry.Geometry.Collapse
