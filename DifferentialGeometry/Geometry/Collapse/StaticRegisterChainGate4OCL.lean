import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCircleTrivAtOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGate2OCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRankTwoAtORK
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainZeroExit74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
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
  (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (hεr : εr < 1 / 2)
  (A : SmoothStageBases74 S) (Htail : ClosedFdcFacts74 (S.goodCut B hT hεr))

abbrev stagesAtZ : ClosedStageGeometry (S.goodCut B hT hεr) (S.zsp02SmoothExit74 hεr) :=
  S.closedStagesAt B hT hεr A (S.zsp02SmoothExit74 hεr)

def edgeExitAtZ : EdgeCutExitWithCharts (S.stagesAtZ B hT hεr A) :=
  S.edgeExitAt2 B hT hNb hcw hεr A (S.zsp02SmoothExit74 hεr)
    (S.edgeCutFactsAt3 B hT hεr A (S.zsp02SmoothExit74 hεr) hNb hcw Htail)

def finalExitAtZ
    (hsat : (S.stagesAtZ B hT hεr A).cut.M₃ = (S.stagesAtZ B hT hεr A).cut.circleRegion) :
    CircleCutExitWithCharts (S.stagesAtZ B hT hεr A) :=
  S.fdc03RemainderAt B hT hεr A (S.zsp02SmoothExit74 hεr)
    (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
    (S.circleCutFactsOfSaturation B hT hεr A (S.zsp02SmoothExit74 hεr) Htail hsat)

theorem closed_rows_gate4
    (X : SlimExit74 (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut)
    (hsat : (S.stagesAtZ B hT hεr A).cut.M₃ = (S.stagesAtZ B hT hεr A).cut.circleRegion)
    (faces : JunctionFaceExitWithCharts (S.stagesAtZ B hT hεr A)
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr) X)
      (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
      (S.finalExitAtZ B hT hNb hcw hεr A Htail hsat))
    (rims : JunctionRimFacts74 (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut
      ((S.stagesAtZ B hT hεr A).rows
        (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr) X)
        (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
        (S.finalExitAtZ B hT hNb hcw hεr A Htail hsat)))
    (hdesc : ∀ e, CornerDescent74 faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank74 faces.facts rims e, Nonempty (CornerDescended74 K)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) := by
  obtain ⟨Rw, L⟩ := S.closed_rows_of_stage_exits B hT hεr A (S.zsp02SmoothExit74 hεr) _ _ _ faces
    (JunctionRimExitWithCharts.ofCornerData faces rims hdesc hrank)
  exact ⟨Rw, L, exists_strongCertificate_of_rows Rw⟩

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
