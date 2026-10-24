import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsLink74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage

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

def ClosedCutChoice74.edgeSourceU {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource K R M δ εr Λz} {B : ClosedBases74 S}
    (D : ClosedCutChoice74 S B) : Set M.X :=
  gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets 1 ∩ D.edgeSource

structure ClosedRowsLinkAt {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
    (D : ClosedCutChoice74 S B) (Rw : Rows W (BoundaryTori.empty W)) : Prop where
  zero : ZeroLink M.ψ.toEquiv Rw.zero S.zeroDom74 S.zeroInner74 S.zeroOuter74 S.zero
  slim : SlimLink M.ψ.toEquiv Rw.slim
    (fun c : Component D.D₃.carrier => S.chain.slimMap ⁻¹' c.1) D.slimSet
  edge : EdgeLinkU M.ψ.toEquiv Rw.edge (S.chain.toGaf02ChainE.cutQ 1)
    S.toE.toRowsSource.height R.edgeLevel D.edgeBaseOpen D.C₂
    (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets 1) D.edgeSet
  circle : CircleLink M.ψ.toEquiv Rw.circle (S.chain.toGaf02ChainE.cutQ 0)
    D.circleBaseOpen D.C₁ D.circleSource D.M₃
  regions : RegionsLink M.ψ.toEquiv Rw S.chain.toGaf02ChainE.cutM1 D.M₂ D.M₃

def ClosedRowsLinkU74 {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
    (Rw : Rows W (BoundaryTori.empty W)) : Prop :=
  ∃ D : ClosedCutChoice74 S B, ClosedRowsLinkAt S B D Rw

end DifferentialGeometry.Geometry.Collapse
