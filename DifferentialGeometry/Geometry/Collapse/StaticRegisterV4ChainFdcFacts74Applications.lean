import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFdcFacts74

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

theorem closedCutChoice_with_fdcFacts_RNUM {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} (B : ClosedBases74 S)
    (N : ClosedRowsNumericsAt74 S) (H : ClosedFdcMemberFacts74 S B) :
    ∃ D : ClosedCutChoice74 S B,
      D.slimSet = (interior S.chain.zeroUnion)ᶜ ∩
        S.chain.slimMap ⁻¹' D.K₃.carrier ∧
      IsCompact D.slimSet ∧ S.chain.zeroUnion ∪ D.slimSet ∪ D.M₂ = univ ∧
      ClosedFdcFacts74 D := by
  obtain ⟨D, h1, h2, h3, -⟩ := exists_closedCutChoice74 S B N.eps_lt N.qe_le N.gamma_nonneg
    N.gamma_le
  exact ⟨D, h1, h2, h3, H.facts D⟩

theorem closedFdcFacts_M₂_compact_RNUM {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} {B : ClosedBases74 S}
    {D : ClosedCutChoice74 S B} (H : ClosedFdcFacts74 D) : IsCompact D.M₂ := by
  rw [H.M₂_eq]
  exact H.edge_compact.union H.remainder_compact

end DifferentialGeometry.Geometry.Collapse
