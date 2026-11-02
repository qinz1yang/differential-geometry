import DifferentialGeometry.Geometry.Collapse.CircleCutTrivialization
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionEdge
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeRankTwo
import DifferentialGeometry.Geometry.Collapse.ClosedZeroDomainExit
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated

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
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (hεr : εr < 1 / 2)
  (A : SmoothStageBases S) (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))

end At

end ClosedChainOrientedRowsSource

theorem register_yields_closed_rows_gate4 (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : ClosedRowsNumerics S, ∃ Hm : ∀ B : ClosedStageBases S,
              ClosedCutDecompositionFactsForAllChoices S B, ∀ (B : ClosedStageBases S) (Ab : SmoothStageBases S)
              (X : SlimExit (S.stagesAtZ B N.strategy_below N.eps_lt Ab).A
                (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut)
              (hsat : (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut.M₃ =
                (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut.circleRegion)
              (faces : JunctionFaceExitWithCharts (S.stagesAtZ B N.strategy_below N.eps_lt Ab)
                (S.slimCutExit B N.strategy_below N.eps_lt Ab
                  (S.zeroDomainExit N.eps_lt) X)
                (S.edgeExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
                  ((Hm B).facts _))
                (S.finalExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
                  ((Hm B).facts _) hsat))
              (rims : JunctionRimFacts (S.stagesAtZ B N.strategy_below N.eps_lt Ab).A
                (S.stagesAtZ B N.strategy_below N.eps_lt Ab).cut
                ((S.stagesAtZ B N.strategy_below N.eps_lt Ab).rows
                  (S.slimCutExit B N.strategy_below N.eps_lt Ab
                    (S.zeroDomainExit N.eps_lt) X)
                  (S.edgeExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
                    ((Hm B).facts _))
                  (S.finalExitAtZ B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
                    ((Hm B).facts _) hsat))),
              (∀ e, CornerDescent faces.facts rims e) →
              (∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) →
              ∃ Rw : Rows (Wseq m) (BoundaryTori.empty (Wseq m)),
                ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw ∧
                Nonempty (StrongCertificate (Wseq m) (BoundaryTori.empty (Wseq m))) := by
  exact (register_yields_fdcFacts K hK A hA Wseq gseq hf hg).elim fun T hT =>
    ⟨T, fun R => (hT.2.2.2 R).elim fun εr hεr => hεr.elim fun δ hδ =>
      hδ.elim fun Λz hΛz => ⟨εr, δ, Λz, hΛz.1, hΛz.2.1,
        hΛz.2.2.elim fun n hn => ⟨n, fun m hm => (hn m hm).elim fun M hM =>
          ⟨M, hM.1, fun x₀ => (hM.2 x₀).elim fun S hS =>
            hS.2.1.elim fun N =>
              ⟨S, hS.1, N, hS.2.2, fun B Ab X hsat faces rims hdesc hrank =>
                @ClosedChainOrientedRowsSource.closed_rows_gate4 K T R (Wseq m)
                  (gseq m) M δ εr Λz S B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
                  ((hS.2.2 B).facts (S.goodCut B N.strategy_below N.eps_lt)) X hsat
                  faces rims hdesc hrank⟩⟩⟩⟩⟩

end DifferentialGeometry.Geometry.Collapse
