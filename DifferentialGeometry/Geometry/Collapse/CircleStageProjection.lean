module

public import DifferentialGeometry.Geometry.Collapse.EdgeStageGeometry
public import DifferentialGeometry.Topology.Manifold.LinearChartSurjectivity
public import DifferentialGeometry.Geometry.Collapse.ClosedChainRowsGeometry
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

def circleStageProjection (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (A : SmoothStageBases S) :
    SmoothSubmersion W 2 where
  Base := ↥(S.chain.toChain.finalBase 0)
  baseCharts := A.circleChartedSpace
  baseSmooth := A.circle_isManifold.1
  parent := S.circleParent
  parent_interior := S.circleParent_interior
  proj := S.circleProj A
  proj_smooth := S.circleProj_smooth A
  proj_submersion := S.circleProj_submersion A

theorem circleStageProjection_parent (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) : (S.circleStageProjection A).parent = S.circleParent :=
  rfl

theorem circleStageProjection_proj_val (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) (x : S.circleParent) :
    (show ↥(S.chain.toChain.finalBase 0) from (S.circleStageProjection A).proj x).1 =
      S.stageProjW 0 x.1 :=
  rfl

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
