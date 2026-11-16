module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Fibration.EmbeddedStratumBases

@[expose] public section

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

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

theorem embedded_bases_row (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    type_of% (S.bases74.embedded_bases_row S.chain.c_lt_adj) :=
  S.bases74.embedded_bases_row S.chain.c_lt_adj

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
