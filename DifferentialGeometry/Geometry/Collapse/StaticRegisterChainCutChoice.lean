import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure ClosedCutChoice74 {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
    extends CutChoiceOn74 S.chain.toGaf02ChainE

theorem exists_closedCutChoice74 {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S) (hεr : εr < 1 / 2)
    (hσc : R.later.err.co.qe ≤ 1 / 2) (hγ : 0 ≤ R.later.circle.γ)
    (hγ1 : R.later.circle.γ ≤ 3 / 4) :
    ∃ D : ClosedCutChoice74 S B,
      D.slimSet = (interior S.chain.zeroUnion)ᶜ ∩
        S.chain.slimMap ⁻¹' D.K₃.carrier ∧
      IsCompact D.slimSet ∧ S.chain.zeroUnion ∪ D.slimSet ∪ D.M₂ = univ ∧
      D.M₃ ⊆ {x | S.chain.toGaf02ChainE.cutQ 0 x ∈ S.chain.toChain.finalBase 0 ∩
        gaf07CircleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets} := by
  exact (S.chain.exists_cutChoice hεr hσc hγ hγ1).elim
    (fun D hD => ⟨{ toCutChoiceOn74 := D }, hD⟩)

end DifferentialGeometry.Geometry.Collapse
