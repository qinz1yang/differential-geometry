module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSmoothBases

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

abbrev SmoothStageBases {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) : Type :=
  SmoothStageBasis S.chain.toChain

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

def smoothBases (S : ClosedChainOrientedRowsSource K R M δ εr Λz) : SmoothStageBases S :=
  S.bases74.toSmoothStageBasis

end ClosedChainOrientedRowsSource

namespace SmoothStageBasis

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainOrientedRowsSource K R M δ εr Λz}

theorem stageMap_ident (A : SmoothStageBases S) (j : Fin 3) (p : M.X) :
    S.toE.toRowsSource.stageMap j p =
      S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j p) :=
  A.later.projection_eq_laterTransport_stageMap j p

end SmoothStageBasis

end DifferentialGeometry.Geometry.Collapse
