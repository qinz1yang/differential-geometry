module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainLinkValues
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkRelations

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

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  (S : ClosedChainOrientedRowsSource K R M δ εr Λz)

abbrev ZeroCentreIndex : Type :=
  S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero.finite_centres.toFinset

def zeroDomain (k : S.ZeroCentreIndex) : Set M.X :=
  zspDomain S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero k S.chain.toChain.E

def zeroInnerBall (k : S.ZeroCentreIndex) : Set M.X :=
  closedBall (S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).center
    (38 / 100 * (S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).radius)

def zeroOuterBall (k : S.ZeroCentreIndex) : Set M.X :=
  ball (S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).center
    (42 / 100 * (S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).radius)

def zero (k : S.ZeroCentreIndex) : M.X → ℝ := fun z =>
  ((S.chain.toChain.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
    (S.chain.toChain.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5

end ClosedChainOrientedRowsSource

structure ClosedRowsLinkAtChoice {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (D : ClosedCutChoice S B) (Rw : Rows W (BoundaryTori.empty W)) : Prop where
  zero : ZeroLink M.ψ.toEquiv Rw.zero S.zeroDomain S.zeroInnerBall S.zeroOuterBall S.zero
  slim : SlimLink M.ψ.toEquiv Rw.slim
    (fun c : Component D.D₃.carrier => S.chain.slimMap ⁻¹' c.1) D.slimSet
  edge : EdgeLink M.ψ.toEquiv Rw.edge (S.chain.toStageChainWithPlanes.cutQ 1)
    S.toE.toRowsSource.height R.edgeLevel D.edgeBaseOpen D.C₂ D.edgeSource D.edgeSet
  circle : CircleLink M.ψ.toEquiv Rw.circle (S.chain.toStageChainWithPlanes.cutQ 0)
    D.circleBaseOpen D.C₁ D.circleSource D.M₃
  regions : RegionsLink M.ψ.toEquiv Rw S.chain.toStageChainWithPlanes.outsideZeroUnionInterior D.M₂ D.M₃

def ClosedRowsLink {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (Rw : Rows W (BoundaryTori.empty W)) : Prop :=
  ∃ D : ClosedCutChoice S B, ClosedRowsLinkAtChoice S B D Rw

namespace ClosedRowsLinkAtChoice

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
  {D : ClosedCutChoice S B} {Rw : Rows W (BoundaryTori.empty W)}

theorem link (L : ClosedRowsLinkAtChoice S B D Rw) : ClosedRowsLink S B Rw :=
  ⟨D, L⟩

theorem circle_region_subset (L : ClosedRowsLinkAtChoice S B D Rw)
    (hM3 : D.M₃ ⊆ {x : M.X | S.chain.toStageChainWithPlanes.cutQ 0 x ∈ S.chain.toChain.finalBase 0 ∩
      circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas}) :
    Rw.circle.region ⊆ S.stageProjW 0 ⁻¹' (S.chain.toChain.finalBase 0 ∩
      circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas) := by
  obtain ⟨ι, -, -, -, -, -, -, hreg⟩ := L.circle
  exact hreg.subset.trans ((Set.image_mono hM3).trans
    (M.ψ.image_eq_preimage_symm (S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' _)).subset)

end ClosedRowsLinkAtChoice

end DifferentialGeometry.Geometry.Collapse
