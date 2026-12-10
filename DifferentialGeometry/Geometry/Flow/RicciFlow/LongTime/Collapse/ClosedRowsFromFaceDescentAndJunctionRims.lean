module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainCutDecomposition

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz)
  (hT : Collapse.ClosedStrategyBelow T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)))
  (hNb : T.Nb = Collapse.maxNb) (hcw : T.cw = Collapse.maxCw) (hεr : εr < 1 / 2)
  (A : Collapse.SmoothStageBases S) (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut hT hεr))

end At

end ClosedChainOrientedRowsSource

theorem register_yields_closed_rows_of_face_descent_and_junction_rims (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : Collapse.ClosedRowsNumerics R εr, ∃ Hm :
              Collapse.ClosedCutDecompositionFactsForAllChoices S, ∀ (Ab : Collapse.SmoothStageBases S)
              (X : SlimExit (S.stagesAtZ N.strategy_below N.eps_lt Ab).A
                (S.stagesAtZ N.strategy_below N.eps_lt Ab).cut)
              (hsat : (S.stagesAtZ N.strategy_below N.eps_lt Ab).cut.M₃ =
                (S.stagesAtZ N.strategy_below N.eps_lt Ab).cut.circleRegion)
              (faces : Collapse.JunctionFaceExitWithCharts (S.stagesAtZ N.strategy_below N.eps_lt Ab)
                (S.slimCutExit N.strategy_below N.eps_lt Ab
                  (S.zeroDomainExit N.eps_lt) X)
                (S.edgeExitAtZ N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
                  (Hm.facts _))
                (S.finalExitAtZ N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
                  (Hm.facts _) hsat))
              (rims : JunctionRimFacts (S.stagesAtZ N.strategy_below N.eps_lt Ab).A
                (S.stagesAtZ N.strategy_below N.eps_lt Ab).cut
                ((S.stagesAtZ N.strategy_below N.eps_lt Ab).rows
                  (S.slimCutExit N.strategy_below N.eps_lt Ab
                    (S.zeroDomainExit N.eps_lt) X)
                  (S.edgeExitAtZ N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
                    (Hm.facts _))
                  (S.finalExitAtZ N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
                    (Hm.facts _) hsat))),
              (∀ e, CornerDescent faces.facts rims e) →
              (∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) →
              ∃ Rw : Rows (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m)),
                Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw ∧
                Nonempty (StrongCertificate (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m))) := by
  exact (register_yields_fdcFacts K hK A hA Wseq gseq hf hg).elim fun T hT =>
    ⟨T, fun R => (hT.2.2.2 R).elim fun εr hεr => hεr.elim fun δ hδ =>
      hδ.elim fun Λz hΛz => ⟨εr, δ, Λz, hΛz.1, hΛz.2.1,
        hΛz.2.2.elim fun n hn => ⟨n, fun m hm => (hn m hm).elim fun M hM =>
          ⟨M, hM.1, fun x₀ => (hM.2 x₀).elim fun S hS =>
            hS.2.1.elim fun N =>
              ⟨S, hS.1, N, hS.2.2, fun Ab X hsat faces rims hdesc hrank =>
                @Collapse.ClosedChainOrientedRowsSource.closed_rows_of_face_descent_and_junction_rims K T R (Wseq m)
                  (gseq m) M δ εr Λz S N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab
                  (hS.2.2.facts (S.goodCut N.strategy_below N.eps_lt)) X hsat
                  faces rims hdesc hrank⟩⟩⟩⟩⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
