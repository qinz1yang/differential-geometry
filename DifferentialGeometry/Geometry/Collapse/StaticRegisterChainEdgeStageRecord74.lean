import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeStage74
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

def edgeStage74 (S : ClosedChainEZRowsSource K R M δ εr Λz) (A : SmoothStageBases74 S) :
    EdgeStage74 W where
  Base := ↥(S.chain.toChain.finalBase 1)
  baseCharts := A.edgeChartedSpace1
  baseSmooth := A.edge_isManifold1.1
  parent := S.edgeParent
  parent_interior := S.edgeParent_interior
  proj := S.edgeProj A
  proj_smooth := S.edgeProj_smooth A
  proj_submersion := S.edgeProj_submersion A
  height := S.edgeHeightP
  height_smooth := S.edgeHeightP_smooth
  level := R.edgeLevel

theorem edgeStage74_parent (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (A : SmoothStageBases74 S) : (S.edgeStage74 A).parent = S.edgeParent :=
  rfl

theorem edgeStage74_level (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (A : SmoothStageBases74 S) : (S.edgeStage74 A).level = 4 * R.later.excl.Δ :=
  rfl

theorem edgeStage74_proj_val (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (A : SmoothStageBases74 S) (x : S.edgeParent) :
    (show ↥(S.chain.toChain.finalBase 1) from (S.edgeStage74 A).proj x).1 =
      S.stageProjW 1 x.1 :=
  rfl

theorem edgeStage74_height (S : ClosedChainEZRowsSource K R M δ εr Λz)
    (A : SmoothStageBases74 S) (x : S.edgeParent) :
    (S.edgeStage74 A).height x = S.edgeHeightW x.1 :=
  rfl

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
