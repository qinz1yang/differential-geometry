module

public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunction
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.RowFaceGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedRowsFromEdgeSetEqualityAndJunctionRims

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
  (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

end At

end ClosedChainOrientedRowsSource

theorem register_yields_closed_rows_of_cut_facts_and_junction_rims (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : ClosedRowsNumerics S, ∀ (B : ClosedStageBases S) (Ab : SmoothStageBases S)
              (zero : ZeroDomainExit S)
              (X : SlimExit (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut)
              (facts : EdgeCutFacts
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut)
              (cf : CircleCutFacts
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut)
              (faces : JunctionFaceExitWithCharts
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero)
                (S.slimCutExit B N.strategy_below N.eps_lt Ab zero X)
                (S.edgeExitAt2 B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                (S.circleCutExitOfFacts B N.strategy_below N.eps_lt Ab zero
                  (S.edgeExitAt2 B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                  cf))
              (rims : JunctionRimFacts
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut
                ((S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).rows
                  (S.slimCutExit B N.strategy_below N.eps_lt Ab zero X)
                  (S.edgeExitAt2 B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                  (S.circleCutExitOfFacts B N.strategy_below N.eps_lt Ab zero
                    (S.edgeExitAt2 B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                    cf))),
              (∀ e, CornerDescent faces.facts rims e) →
              (∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) →
              ∃ Rw : Rows (Wseq m) (BoundaryTori.empty (Wseq m)),
                ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw ∧
                Nonempty (StrongCertificate (Wseq m) (BoundaryTori.empty (Wseq m))) := by
  obtain ⟨T, hR⟩ := register_yields_closed_rows_gate K hK A hA Wseq gseq hf hg
  refine ⟨T, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, h0, h14, n, hn⟩ := hR R
  refine ⟨εr, δ, Λz, h0, h14, n, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := hn m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hx, N, hB⟩ := hS x₀
  exact ⟨S, hx, N, fun B Ab zero =>
    S.closed_rows_of_cut_facts_and_junction_rims B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero⟩

end DifferentialGeometry.Geometry.Collapse
