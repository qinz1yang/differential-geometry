import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCoverAtOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExitsAtOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFdcFacts74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCutOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsOfExports
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainTransport74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsAtGoodCut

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

theorem remainingRowExitsU74_of_parts
    (X : SlimExit74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (edge : EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (cf : CircleCutFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero)
      (S.zsp04ExitAt B hT hεr A zero X) edge (S.fdc03RemainderAt B hT hεr A zero edge cf))
    (rims : JunctionRimExitWithCharts (S.closedStagesAt B hT hεr A zero)
      (S.zsp04ExitAt B hT hεr A zero X) edge (S.fdc03RemainderAt B hT hεr A zero edge cf)
      faces) :
    RemainingRowExits S B (S.goodCut B hT hεr) :=
  S.remaining_row_exits_of_stage_exits B hT hεr A zero
    (S.zsp04ExitAt B hT hεr A zero X) edge
    (S.fdc03RemainderAt B hT hεr A zero edge cf) faces rims

theorem exists_rows_link_with_values (Htail : ClosedFdcFacts74 (S.goodCut B hT hεr))
    (X : SlimExit74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (edge : EdgeCutExitWithCharts (S.closedStagesAt B hT hεr A zero))
    (cf : CircleCutFacts74 (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (faces : JunctionFaceExitWithCharts (S.closedStagesAt B hT hεr A zero)
      (S.zsp04ExitAt B hT hεr A zero X) edge (S.fdc03RemainderAt B hT hεr A zero edge cf))
    (rims : JunctionRimExitWithCharts (S.closedStagesAt B hT hεr A zero)
      (S.zsp04ExitAt B hT hεr A zero X) edge (S.fdc03RemainderAt B hT hεr A zero edge cf)
      faces) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      (M.ψ '' (S.goodCut B hT hεr).edgeSet = M.ψ '' (S.goodCut B hT hεr).M₂ ∩
          (S.stageProjW 1 ⁻¹' (S.chain.toChain.finalBase 1 ∩
            edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) ∩
          {x | S.edgeHeightW x ≤ R.edgeLevel}) ∧
        M.ψ '' (S.goodCut B hT hεr).M₃ ⊆ S.stageProjW 0 ⁻¹'
          (S.chain.toChain.finalBase 0 ∩
            gaf07CircleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets) ∧
        M.ψ '' S.chain.zeroUnion ∪ M.ψ '' (S.goodCut B hT hεr).slimSet ∪
          M.ψ '' (S.goodCut B hT hεr).M₂ = univ ∧
        ∀ j x, S.stageProjW j x =
          S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j (M.ψ.symm x))) ∧
      (M.ψ '' (S.goodCut B hT hεr).M₃ = M.ψ '' (S.goodCut B hT hεr).M₂ \
          relInt (M.ψ '' (S.goodCut B hT hεr).M₂)
            (M.ψ '' (S.goodCut B hT hεr).edgeSet) ∧
        M.ψ '' frontier (S.goodCut B hT hεr).slimSet =
          frontier (M.ψ '' (S.goodCut B hT hεr).slimSet) ∧
        (∀ j (T' : Set (BlockSpace (fun _ : CGPTag
            S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
            S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => EuclideanSpace ℝ (Fin 2)))),
          (S.chain.toGaf02ChainE.cutQ j ∘ M.ψ.symm) ⁻¹' T' =
            M.ψ '' (S.chain.toGaf02ChainE.cutQ j ⁻¹' T')) ∧
        M.ψ '' (S.goodCut B hT hεr).edgeSource =
          (S.chain.toGaf02ChainE.cutQ 1 ∘ M.ψ.symm) ⁻¹'
            (S.goodCut B hT hεr).edgeBaseOpen ∧
        M.ψ '' (S.goodCut B hT hεr).circleSource =
          (S.chain.toGaf02ChainE.cutQ 0 ∘ M.ψ.symm) ⁻¹'
            (S.goodCut B hT hεr).circleBaseOpen) ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  closed_rows_values_atDR S B hT hεr Htail
    (S.remainingRowExitsU74_of_parts B hT hεr A zero X edge cf faces rims)

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
