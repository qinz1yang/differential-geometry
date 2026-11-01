import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsOfExports
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainStagesCutOCL
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits74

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

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (zero : ZeroDomainExit S)

def zsp04ExitAt
    (X : SlimExit74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut) :
    SlimCutExitWithCharts (S.closedStagesAt B hT hεr A zero) :=
  ⟨slimCutPieces_of_exit74 X⟩

def exitsAt
    (slim : SlimCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (edge : EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (final : CircleCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final)
    (rims : JunctionRimExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final
      faces) :
    ClosedExitsOver (S.goodCut B hT hεr) where
  zero := zero
  stages := S.closedStagesAt B hT hεr A zero
  slim := slim
  edge := edge
  remainder := final
  faces := faces
  rims := rims

theorem exitsAt_stages
    (slim : SlimCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (edge : EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (final : CircleCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final)
    (rims : JunctionRimExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final
      faces) :
    (S.exitsAt B hT hεr A zero slim edge final faces rims).stages =
      S.closedStagesAt B hT hεr A zero :=
  rfl

theorem remaining_row_exits_of_stage_exits
    (slim : SlimCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (edge : EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (final : CircleCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final)
    (rims : JunctionRimExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final
      faces) :
    RemainingRowExits S B (S.goodCut B hT hεr) :=
  ⟨fun _ => ⟨S.exitsAt B hT hεr A zero slim edge final faces rims⟩⟩

theorem closed_rows_of_stage_exits
    (slim : SlimCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (edge : EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (final : CircleCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final)
    (rims : JunctionRimExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final
      faces) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw :=
  exists_rows_link_of_geometricExports S B
    (S.exitsAt B hT hεr A zero slim edge final faces rims).toExports

theorem closed_rows_of_chain_outputs
    (slim : SlimCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (edge : EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (final : CircleCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final)
    (rims : JunctionRimExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final
      faces) :
    ∃ Rw : Rows W (BoundaryTori.empty W), closedRowsLink S B Rw :=
  Exists.elim (S.closed_rows_of_stage_exits B hT hεr A zero slim edge final faces rims)
    (fun Rw L => ⟨Rw, S.goodCut B hT hεr, L⟩)

theorem certificate_of_stage_exits
    (slim : SlimCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (edge : EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (final : CircleCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final)
    (rims : JunctionRimExitWithCharts (S.closedStagesAt B hT hεr A zero) slim edge final
      faces) :
    Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  Exists.elim (S.closed_rows_of_stage_exits B hT hεr A zero slim edge final faces rims)
    (fun Rw _ => exists_strongCertificate_of_rows Rw)

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
