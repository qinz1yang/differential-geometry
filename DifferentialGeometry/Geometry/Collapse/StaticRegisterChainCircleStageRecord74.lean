import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCircleStage74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

def circleStage74 (S : ClosedChainEZRowsSource K R M δ εr Λz) (A : SmoothStageBases74 S) :
    StageProj74 W 2 where
  Base := ↥(S.chain.toChain.finalBase 0)
  baseCharts := A.circleChartedSpace
  baseSmooth := A.circle_isManifold.1
  parent := S.circleParent
  parent_interior := S.circleParent_interior
  proj := S.circleProj A
  proj_smooth := S.circleProj_smooth A
  proj_submersion := S.circleProj_submersion A

theorem circleStage74_parent (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (A : SmoothStageBases74 S) : (S.circleStage74 A).parent = S.circleParent :=
  rfl

theorem circleStage74_proj_val (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (A : SmoothStageBases74 S) (x : S.circleParent) :
    (show ↥(S.chain.toChain.finalBase 0) from (S.circleStage74 A).proj x).1 =
      S.stageProjW 0 x.1 :=
  rfl

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
