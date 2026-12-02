module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Cutoff.UniformAxisCutoff
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Manifold.OneManifold.AdaptedChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Geometry.Collapse.ClosedCutChoiceGeometry
public import DifferentialGeometry.Geometry.Collapse.EdgeStageGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry.Collapse

theorem closedRowsNumerics_of_register {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (hεr : εr < 1 / 2)
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) : ClosedRowsNumerics S := by
  obtain ⟨-, -, hgram, -⟩ := hT.complete_caps
  obtain ⟨hγ0, hγ1, -⟩ := R.gram_request_of_below hgram
  exact ⟨hεr, R.later.qe_le_half, hγ0.le,
    hγ1.le.trans (by norm_num : (1 : ℝ) / 100 ≤ 3 / 4),
    (R.later.e₀_lt.trans_le (min_le_left _ _)).le, hT, hNb, hcw⟩

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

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
