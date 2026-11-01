import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimEndFreeOCL
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainSlimEndFreeOCL
import DifferentialGeometry.Geometry.Collapse.LocalExport.ClosedMemberModel
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExitsAtOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGate4OCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsEZ
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimExitAt3OCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSmoothBases
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainZeroExit74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy
import DifferentialGeometry.Geometry.Fibration.StageChain
import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
import DifferentialGeometry.Geometry.Fibration.StageChainPatches
import DifferentialGeometry.Geometry.Fibration.StageTargets
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageGeometry

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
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
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (hK : 5 ≤ K)
  (edge : EdgeCutExitWithCharts (S.stagesAtZ B hT hεr A))
  (final : CircleCutExitWithCharts (S.stagesAtZ B hT hεr A))

theorem slimEnd3_circleFibreConst
    (en : ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).slimPieces.NewEnd)
    (x y : ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).circle.domain)
    (hx : (x : W.Carrier) ∈ (((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).slimPieces.residualNear (.inr en) :
          Set W.Carrier))
    (hy : (y : W.Carrier) ∈ (((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).slimPieces.residualNear (.inr en) :
          Set W.Carrier))
    (hxy : ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).circle.proj y =
      ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).circle.proj x) :
    ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).slimPieces.residualFn (.inr en) x.1 =
    ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).slimPieces.residualFn (.inr en) y.1 := by
  have hπ0 := gafStageQ_zero_starProjection
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets
  have hxp : (x : W.Carrier) ∈ (S.stagesAtZ B hT hεr A).A.circle.parent :=
    (S.stagesAtZ B hT hεr A).A.circle.restrictParent_le _ x.2
  have hyp : (y : W.Carrier) ∈ (S.stagesAtZ B hT hεr A).A.circle.parent :=
    (S.stagesAtZ B hT hεr A).A.circle.restrictParent_le _ y.2
  have hqx := (S.stagesAtZ B hT hεr A).circle_ident.proj_eq ⟨x, hxp⟩
  have hqy := (S.stagesAtZ B hT hεr A).circle_ident.proj_eq ⟨y, hyp⟩
  have hq : S.chain.toGaf02ChainE.cutQ 0 (M.ψ.symm y) =
      S.chain.toGaf02ChainE.cutQ 0 (M.ψ.symm x) :=
    hqy.symm.trans ((congrArg (fun v : (S.stagesAtZ B hT hεr A).cut.circleBaseOpen =>
      (S.stagesAtZ B hT hεr A).ιcircle v.1) hxy).trans hqx)
  have hE : S.chain.toChain.E (M.ψ.symm x) = S.chain.toChain.E (M.ψ.symm y) := by
    have h : (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 0).starProjection
          (S.chain.toChain.E (M.ψ.symm y)) =
      (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 0).starProjection
          (S.chain.toChain.E (M.ψ.symm x)) := hq
    rw [hπ0, hπ0] at h
    exact h.symm
  exact S.slimEnd3_fibreConst B hT hεr A hK en hx hy hE

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
