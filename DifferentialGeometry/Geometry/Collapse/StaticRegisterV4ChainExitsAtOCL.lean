import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainStagesCutOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainRowsOfExportsU74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.SlimPiecesOfExits74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S)

def zsp04ExitAt_OCL
    (X : SlimExit74 (S.closedStagesAt_OCL B hT hεr A zero).A
      (S.closedStagesAt_OCL B hT hεr A zero).cut) :
    ZSP04SmoothExitU74 (S.closedStagesAt_OCL B hT hεr A zero) :=
  ⟨slimCutPieces_of_exit74 X⟩

def exitsAt_OCL
    (slim : ZSP04SmoothExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (edge : EDP04WholeDiskExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (final : FDC03ActualRemainderU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (faces : EDP05HorizontalExitU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final)
    (rims : EDP06CircleAgreementU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final
      faces) :
    ClosedExitsOverU74 (S.goodCut_OCL B hT hεr) where
  zero := zero
  stages := S.closedStagesAt_OCL B hT hεr A zero
  slim := slim
  edge := edge
  final := final
  faces := faces
  rims := rims

theorem exitsAt_stages_OCL
    (slim : ZSP04SmoothExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (edge : EDP04WholeDiskExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (final : FDC03ActualRemainderU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (faces : EDP05HorizontalExitU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final)
    (rims : EDP06CircleAgreementU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final
      faces) :
    (S.exitsAt_OCL B hT hεr A zero slim edge final faces rims).stages =
      S.closedStagesAt_OCL B hT hεr A zero :=
  rfl

theorem remainingActualRowExitsU74_at_OCL
    (slim : ZSP04SmoothExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (edge : EDP04WholeDiskExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (final : FDC03ActualRemainderU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (faces : EDP05HorizontalExitU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final)
    (rims : EDP06CircleAgreementU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final
      faces) :
    RemainingActualRowExitsU74 S B (S.goodCut_OCL B hT hεr) :=
  ⟨fun _ => ⟨S.exitsAt_OCL B hT hεr A zero slim edge final faces rims⟩⟩

theorem closed_rows_at_OCL
    (slim : ZSP04SmoothExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (edge : EDP04WholeDiskExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (final : FDC03ActualRemainderU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (faces : EDP05HorizontalExitU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final)
    (rims : EDP06CircleAgreementU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final
      faces) :
    ∃ Rw : FC39RowsV2 W (BoundaryTori.empty W),
      ClosedRowsLinkAtU74 S B (S.goodCut_OCL B hT hεr) Rw :=
  closed_rows_of_geometric_exports_atU74 S B
    (S.exitsAt_OCL B hT hεr A zero slim edge final faces rims).toExports

theorem closed_rows_of_chain_outputs_OCL
    (slim : ZSP04SmoothExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (edge : EDP04WholeDiskExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (final : FDC03ActualRemainderU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (faces : EDP05HorizontalExitU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final)
    (rims : EDP06CircleAgreementU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final
      faces) :
    ∃ Rw : FC39RowsV2 W (BoundaryTori.empty W), ClosedRowsLinkU74 S B Rw :=
  Exists.elim (S.closed_rows_at_OCL B hT hεr A zero slim edge final faces rims)
    (fun Rw L => ⟨Rw, S.goodCut_OCL B hT hεr, L⟩)

theorem closed_strongCertificate_at_OCL
    (slim : ZSP04SmoothExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (edge : EDP04WholeDiskExitU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (final : FDC03ActualRemainderU74 (S.closedStagesAt_OCL B hT hεr A zero))
    (faces : EDP05HorizontalExitU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final)
    (rims : EDP06CircleAgreementU74 (S.closedStagesAt_OCL B hT hεr A zero) slim edge final
      faces) :
    Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  Exists.elim (S.closed_rows_at_OCL B hT hεr A zero slim edge final faces rims)
    (fun Rw _ => exists_strongCertificate_of_rows_GFIN Rw)

end At

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
