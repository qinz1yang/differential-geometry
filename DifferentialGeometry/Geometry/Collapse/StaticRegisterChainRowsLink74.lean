import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainLinkValues74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkKernel74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)

abbrev ZeroIdx74 : Type :=
  S.F.family.toLocalChartPacketsC14.zero.finite_centres.toFinset

def zeroDom74 (k : S.ZeroIdx74) : Set M.X :=
  zspDomain_ZSP35 S.F.family.toLocalChartPacketsC14.toLocalChartFamily
    S.F.family.toLocalChartPacketsC14.zero k S.chain.toChain.E

def zeroInner74 (k : S.ZeroIdx74) : Set M.X :=
  closedBall (S.F.family.toLocalChartPacketsC14.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).center
    (38 / 100 * (S.F.family.toLocalChartPacketsC14.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).radius)

def zeroOuter74 (k : S.ZeroIdx74) : Set M.X :=
  ball (S.F.family.toLocalChartPacketsC14.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).center
    (42 / 100 * (S.F.family.toLocalChartPacketsC14.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).radius)

def zeroUV74 (k : S.ZeroIdx74) : M.X → ℝ := fun z =>
  ((S.chain.toChain.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
    (S.chain.toChain.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5

end ClosedChainEZRowsSource_RGC

structure ClosedRowsLinkAt74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (D : ClosedCutChoice74 S B) (Rw : FC39RowsV2 W (BoundaryTori.empty W)) : Prop where
  zero : ZeroLink_LND74 M.ψ.toEquiv Rw.zero S.zeroDom74 S.zeroInner74 S.zeroOuter74 S.zeroUV74
  slim : SlimLink_LND74 M.ψ.toEquiv Rw.slim
    (fun c : ActualComponent D.D₃.carrier => S.chain.slimMap_ZSP35 ⁻¹' c.1) D.slimSet
  edge : EdgeLink_LND74 M.ψ.toEquiv Rw.edge (S.chain.toGaf02ChainE.cutQ_R74 1)
    S.toE_RGC.toRowsSource_RGC.height R.edgeLevel_R74 D.edgeBaseOpen D.C₂ D.edgeSource D.edgeSet
  circle : CircleLink_LND74 M.ψ.toEquiv Rw.circle (S.chain.toGaf02ChainE.cutQ_R74 0)
    D.circleBaseOpen D.C₁ D.circleSource D.M₃
  regions : RegionsLink_LND74 M.ψ.toEquiv Rw S.chain.toGaf02ChainE.cutM1_R74 D.M₂ D.M₃

def ClosedRowsLink {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (Rw : FC39RowsV2 W (BoundaryTori.empty W)) : Prop :=
  ∃ D : ClosedCutChoice74 S B, ClosedRowsLinkAt74 S B D Rw

namespace ClosedRowsLinkAt74

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
  {D : ClosedCutChoice74 S B} {Rw : FC39RowsV2 W (BoundaryTori.empty W)}

theorem link (L : ClosedRowsLinkAt74 S B D Rw) : ClosedRowsLink S B Rw :=
  ⟨D, L⟩

theorem circle_region_subset (L : ClosedRowsLinkAt74 S B D Rw)
    (hM3 : D.M₃ ⊆ {x : M.X | S.chain.toGaf02ChainE.cutQ_R74 0 x ∈ S.chain.toChain.finalBase_BAS 0 ∩
      gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets}) :
    Rw.circle.region ⊆ S.stageProjW_R74 0 ⁻¹' (S.chain.toChain.finalBase_BAS 0 ∩
      gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets) := by
  obtain ⟨ι, -, -, -, -, -, -, hreg⟩ := L.circle
  exact hreg.subset.trans ((Set.image_mono hM3).trans
    (preimage_symm_R74 M.ψ (S.chain.toGaf02ChainE.cutQ_R74 0) _).symm.subset)

end ClosedRowsLinkAt74

end DifferentialGeometry.Geometry.Collapse
