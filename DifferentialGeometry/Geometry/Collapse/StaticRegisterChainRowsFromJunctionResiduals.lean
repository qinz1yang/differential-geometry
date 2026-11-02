import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCutDecompositionValidity
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem closed_rowsAt_of_residuals {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics S)
    (B : ClosedStageBases S)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt))
    (hres : ∃ (Ab : SmoothStageBases S)
      (X : SlimExit (S.stagesAtZ B N.strategy_below N.eps_lt Ab).A
        (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut)
      (hsat : (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut.M₃ =
        (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut.circleRegion)
      (faces : JunctionFaceExitWithCharts (S.stagesAtZ B N.strategy_below N.eps_lt Ab)
        (S.slimCutExit B N.strategy_below N.eps_lt Ab (S.zeroDomainExit N.eps_lt) X)
        (S.edgeExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail)
        (S.finalExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail hsat))
      (rims : JunctionRimFacts (S.stagesAtZ B N.strategy_below N.eps_lt Ab).A
        (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut
        ((S.stagesAtZ B N.strategy_below N.eps_lt Ab).rows
          (S.slimCutExit B N.strategy_below N.eps_lt Ab (S.zeroDomainExit N.eps_lt) X)
          (S.edgeExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail)
          (S.finalExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail hsat))),
      Nonempty (∀ e, CornerDescent faces.facts rims e) ∧
        ∀ e, ∃ Kr : CornerRank faces.facts rims e, Nonempty (CornerDescended Kr)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw := by
  obtain ⟨Ab, X, hsat, faces, rims, ⟨hdesc⟩, hrank⟩ := hres
  obtain ⟨Rw, L, -⟩ := S.closed_rows_gate4 B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
    Htail X hsat faces rims hdesc hrank
  exact ⟨Rw, L⟩

end DifferentialGeometry.Geometry.Collapse
