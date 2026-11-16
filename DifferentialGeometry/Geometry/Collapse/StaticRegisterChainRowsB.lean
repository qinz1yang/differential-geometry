module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainOrientedRowsSource
public import DifferentialGeometry.Geometry.Fibration.StageChainBasesApplications

@[expose] public section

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

abbrev ClosedStageBases {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) : Type :=
  StageBases S.chain.toChain S.chain.rough

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

def bases74 (S : ClosedChainOrientedRowsSource K R M δ εr Λz) : ClosedStageBases S :=
  S.chain.bases

end ClosedChainOrientedRowsSource

namespace ClosedStageBases

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainOrientedRowsSource K R M δ εr Λz}

theorem stageMap_ident (B : ClosedStageBases S) (j : Fin 3) (p : M.X) :
    S.toE.toRowsSource.stageMap j p =
      S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j p) :=
  B.later.projection_eq_laterTransport j p

theorem mapsTo (B : ClosedStageBases S) (j : Fin 3) :
    MapsTo (S.toE.toRowsSource.stageMap j)
      (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas j)
      (S.chain.toChain.finalBase j) :=
  B.later.mapsTo_base j

theorem fibre_eq (B : ClosedStageBases S) {j : Fin 3}
    {w₀ : BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => ℝ²)}
    (hw₀ : w₀ ∈ S.chain.toChain.markedBase j) {p : M.X}
    (hp : p ∈ S.chain.toChain.carrier j) :
    S.toE.toRowsSource.stageMap j p = S.chain.toChain.laterTransport j w₀ ↔
      S.chain.toChain.stageMap j p = w₀ :=
  StageBases.fibre_eq B hw₀ hp

end ClosedStageBases

end DifferentialGeometry.Geometry.Collapse
