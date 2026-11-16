module

public import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_closedCutChoice_with_fdcFacts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} (B : ClosedStageBases S)
    (N : ClosedRowsNumerics S) (H : ClosedCutDecompositionFactsForAllChoices S B) :
    ∃ D : ClosedCutChoice S B,
      D.slimSet = (interior S.chain.zeroUnion)ᶜ ∩
        S.chain.slimMap ⁻¹' D.K₃.carrier ∧
      IsCompact D.slimSet ∧ S.chain.zeroUnion ∪ D.slimSet ∪ D.M₂ = univ ∧
      ClosedCutDecompositionFacts D := by
  obtain ⟨D, h1, h2, h3, -⟩ := exists_closedCutChoice S B N.eps_lt N.qe_le N.gamma_nonneg
    N.gamma_le
  exact ⟨D, h1, h2, h3, H.facts D⟩

theorem closedFdcFacts_M₂_compact {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {D : ClosedCutChoice S B} (H : ClosedCutDecompositionFacts D) : IsCompact D.M₂ := by
  rw [H.M₂_eq]
  exact H.edge_compact.union H.remainder_compact

end DifferentialGeometry.Geometry.Collapse
