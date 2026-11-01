import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsEZ
import DifferentialGeometry.Geometry.Fibration.StageChainBasesApplications

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

abbrev ClosedBases74 {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource K R M δ εr Λz) : Type :=
  Gaf02Bases S.chain.toChain S.chain.rough

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

def bases74 (S : ClosedChainEZRowsSource K R M δ εr Λz) : ClosedBases74 S :=
  S.chain.bases

end ClosedChainEZRowsSource

namespace ClosedBases74

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainEZRowsSource K R M δ εr Λz}

theorem stageMap_ident (B : ClosedBases74 S) (j : Fin 3) (p : M.X) :
    S.toE.toRowsSource.stageMap j p =
      S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j p) :=
  B.later.projection_eq_laterTransport j p

theorem mapsTo (B : ClosedBases74 S) (j : Fin 3) :
    MapsTo (S.toE.toRowsSource.stageMap j)
      (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets j)
      (S.chain.toChain.finalBase j) :=
  B.later.mapsTo_base j

theorem fibre_eq (B : ClosedBases74 S) {j : Fin 3}
    {w₀ : BlockSpace (fun _ : CGPTag S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => ℝ²)}
    (hw₀ : w₀ ∈ S.chain.toChain.markedBase j) {p : M.X}
    (hp : p ∈ S.chain.toChain.carrier j) :
    S.toE.toRowsSource.stageMap j p = S.chain.toChain.laterTransport j w₀ ↔
      S.chain.toChain.stageMap j p = w₀ :=
  Gaf02Bases.fibre_eq B hw₀ hp

end ClosedBases74

end DifferentialGeometry.Geometry.Collapse
