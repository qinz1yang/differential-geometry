import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdpE
import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows
import DifferentialGeometry.Geometry.Fibration.StageChainZeroDomainExtraction
import DifferentialGeometry.Geometry.Fibration.EdgeBaseTotal
import DifferentialGeometry.Geometry.Fibration.EdgeHeightProperties
import DifferentialGeometry.Geometry.Fibration.SlimPieceBundle
import DifferentialGeometry.Geometry.Fibration.EdgeDiskBundleSublevel
import DifferentialGeometry.Geometry.Fibration.CircleRemainderFibreConstancy
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsNumerics
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.SlimBundleBase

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

namespace ClosedStaticRegister

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}

end ClosedStaticRegister

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainOrientedRowsSource K R M δ εr Λz}

theorem slim_bundle_row (N : ClosedRowsNumerics S) (hK : 5 ≤ K) :
    type_of% (S.chain.slim_bundle_row N.eps_lt hK) :=
  S.chain.slim_bundle_row N.eps_lt hK

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
