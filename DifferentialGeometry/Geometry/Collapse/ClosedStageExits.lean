module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsOfExports
public import DifferentialGeometry.Geometry.Collapse.ClosedStageCut
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

def slimCutExit
    (X : SlimExit (S.closedStagesAt hT hεr A zero).A
      (S.closedStagesAt hT hεr A zero).cut) :
    SlimCutExitWithCharts (S.closedStagesAt hT hεr A zero) :=
  ⟨slimCutPiecesOfExit X⟩

def exitsAt
    (slim : SlimCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (edge : EdgeCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (final : CircleCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt hT hεr A zero) slim edge final)
    (rims : JunctionRimExitWithCharts (S.closedStagesAt hT hεr A zero) slim edge final
      faces) :
    ClosedExitsOver (S.goodCut hT hεr) where
  zero := zero
  stages := S.closedStagesAt hT hεr A zero
  slim := slim
  edge := edge
  remainder := final
  faces := faces
  rims := rims

theorem exitsAt_stages
    (slim : SlimCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (edge : EdgeCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (final : CircleCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt hT hεr A zero) slim edge final)
    (rims : JunctionRimExitWithCharts (S.closedStagesAt hT hεr A zero) slim edge final
      faces) :
    (S.exitsAt hT hεr A zero slim edge final faces rims).stages =
      S.closedStagesAt hT hεr A zero :=
  rfl

theorem remaining_row_exits_of_stage_exits
    (slim : SlimCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (edge : EdgeCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (final : CircleCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt hT hεr A zero) slim edge final)
    (rims : JunctionRimExitWithCharts (S.closedStagesAt hT hεr A zero) slim edge final
      faces) :
    RemainingRowExits S (S.goodCut hT hεr) :=
  ⟨fun _ => ⟨S.exitsAt hT hεr A zero slim edge final faces rims⟩⟩

theorem closed_rows_of_stage_exits
    (slim : SlimCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (edge : EdgeCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (final : CircleCutExitWithCharts (S.closedStagesAt hT hεr A zero))
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt hT hεr A zero) slim edge final)
    (rims : JunctionRimExitWithCharts (S.closedStagesAt hT hεr A zero) slim edge final
      faces) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S (S.goodCut hT hεr) Rw :=
  exists_rows_link_of_geometricExports S
    (S.exitsAt hT hεr A zero slim edge final faces rims).toExports

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
