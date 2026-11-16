module

public import DifferentialGeometry.Geometry.Collapse.EdgeStageGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry

@[expose] public section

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

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

def edgeStageProjection (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (A : SmoothStageBases S) :
    EdgeHeightSubmersion W where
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

theorem edgeStageProjection_parent (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) : (S.edgeStageProjection A).parent = S.edgeParent :=
  rfl

theorem edgeStageProjection_level (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) : (S.edgeStageProjection A).level = 4 * R.later.excl.Δ :=
  rfl

theorem edgeStageProjection_proj_val (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) (x : S.edgeParent) :
    (show ↥(S.chain.toChain.finalBase 1) from (S.edgeStageProjection A).proj x).1 =
      S.stageProjW 1 x.1 :=
  rfl

theorem edgeStageProjection_height (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) (x : S.edgeParent) :
    (S.edgeStageProjection A).height x = S.edgeHeightW x.1 :=
  rfl

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
