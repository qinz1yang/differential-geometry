import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdpE
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExitsOfRows74
import DifferentialGeometry.Geometry.Fibration.StageChainEZeroDomainsFc35
import DifferentialGeometry.Geometry.Fibration.StageChainEdp02Row
import DifferentialGeometry.Geometry.Fibration.StageChainEdp03Row
import DifferentialGeometry.Geometry.Fibration.StageChainFc36Row
import DifferentialGeometry.Geometry.Fibration.StageChainFc37Row
import DifferentialGeometry.Geometry.Fibration.StageChainFc38Row
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainRowsNumerics74
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.StageChainFc36Row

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

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainEZRowsSource K R M δ εr Λz}

theorem fc36_row_RNUM (N : ClosedRowsNumericsAt74 S) (hK : 5 ≤ K) :
    type_of% (S.chain.slim_bundle_row N.eps_lt hK) :=
  S.chain.slim_bundle_row N.eps_lt hK

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
