module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimExitRealization

@[expose] public section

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

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (hεr : εr < 1 / 2)
  (A : SmoothStageBases S) (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))

def slimExit (hK : 5 ≤ K) :
    SlimExit (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut :=
  Classical.choice (S.nonempty_slimExit B hT hεr (S.zeroDomainExit hεr)
    (S.stagesAtZ B hT hεr A) hK)

theorem closed_rows_and_certificate_of_junction_data (hK : 5 ≤ K)
    (hsat : (S.stagesAtZ B hT hεr A).cut.M₃ = (S.stagesAtZ B hT hεr A).cut.circleRegion)
    (faces : JunctionFaceExitWithCharts (S.stagesAtZ B hT hεr A)
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExit B hT hεr A hK))
      (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
      (S.finalExitAtZ B hT hNb hcw hεr A Htail hsat))
    (rims : JunctionRimFacts (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut
      ((S.stagesAtZ B hT hεr A).rows
        (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
          (S.slimExit B hT hεr A hK))
        (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
        (S.finalExitAtZ B hT hNb hcw hεr A Htail hsat)))
    (hdesc : ∀ e, CornerDescent faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  S.closed_rows_of_face_descent_and_junction_rims B hT hNb hcw hεr A Htail (S.slimExit B hT hεr A hK) hsat faces
    rims hdesc hrank

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
