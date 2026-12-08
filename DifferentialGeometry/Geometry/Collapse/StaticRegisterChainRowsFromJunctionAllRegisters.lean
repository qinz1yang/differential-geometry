module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Gate

variable (K : ℕ) (hres : ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (W : CompactCarrier.{0})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics R εr)
      (Htail : ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt)),
      ∃ (Ab : SmoothStageBases S)
        (X : SlimExit (S.stagesAtZ N.strategy_below N.eps_lt Ab).A
          (S.stagesAtZ N.strategy_below N.eps_lt Ab).cut)
        (hsat : (S.stagesAtZ N.strategy_below N.eps_lt Ab).cut.M₃ =
          (S.stagesAtZ N.strategy_below N.eps_lt Ab).cut.circleRegion)
        (faces : JunctionFaceExitWithCharts (S.stagesAtZ N.strategy_below N.eps_lt Ab)
          (S.slimCutExit N.strategy_below N.eps_lt Ab (S.zeroDomainExit N.eps_lt) X)
          (S.edgeExitAtZ N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail)
          (S.finalExitAtZ N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail hsat))
        (rims : JunctionRimFacts (S.stagesAtZ N.strategy_below N.eps_lt Ab).A
          (S.stagesAtZ N.strategy_below N.eps_lt Ab).cut
          ((S.stagesAtZ N.strategy_below N.eps_lt Ab).rows
            (S.slimCutExit N.strategy_below N.eps_lt Ab (S.zeroDomainExit N.eps_lt) X)
            (S.edgeExitAtZ N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail)
            (S.finalExitAtZ N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail hsat))),
        Nonempty (∀ e, CornerDescent faces.facts rims e) ∧
          ∀ e, ∃ Kr : CornerRank faces.facts rims e, Nonempty (CornerDescended Kr))

include hres

theorem closed_rowsAt_all_of_residuals :
    ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (W : CompactCarrier.{0})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics R εr),
      ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt) →
      ∃ Rw : Rows W (BoundaryTori.empty W),
        ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw :=
  fun T R W g M δ εr Λz S N Htail =>
    closed_rowsAt_of_residuals S N Htail (hres T R W g M δ εr Λz S N Htail)

end Gate

end DifferentialGeometry.Geometry.Collapse
