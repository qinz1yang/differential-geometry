module

public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunction
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.RowFaceGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedRowsFromEdgeSetEqualityAndJunctionRims

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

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
  (hNb : T.Nb = Collapse.maxNb) (hcw : T.cw = Collapse.maxCw)
  (hεr : εr < 1 / 2) (A : Collapse.SmoothStageBases S) (zero : Collapse.ZeroDomainExit S)

end At

end ClosedChainOrientedRowsSource

theorem register_yields_closed_rows_of_cut_facts_and_junction_rims (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : Collapse.ClosedRowsNumerics R εr, ∀ (Ab : Collapse.SmoothStageBases S)
              (zero : Collapse.ZeroDomainExit S)
              (X : SlimExit (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).cut)
              (facts : EdgeCutFacts
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).cut)
              (cf : CircleCutFacts
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).cut)
              (faces : Collapse.JunctionFaceExitWithCharts
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero)
                (S.slimCutExit N.strategy_below N.eps_lt Ab zero X)
                (S.edgeExitAt2 N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                (S.circleCutExitOfFacts N.strategy_below N.eps_lt Ab zero
                  (S.edgeExitAt2 N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                  cf))
              (rims : JunctionRimFacts
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).cut
                ((S.closedStagesAt N.strategy_below N.eps_lt Ab zero).rows
                  (S.slimCutExit N.strategy_below N.eps_lt Ab zero X)
                  (S.edgeExitAt2 N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                  (S.circleCutExitOfFacts N.strategy_below N.eps_lt Ab zero
                    (S.edgeExitAt2 N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                    cf))),
              (∀ e, CornerDescent faces.facts rims e) →
              (∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) →
              ∃ Rw : Rows (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m)),
                Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw ∧
                Nonempty (StrongCertificate (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m))) := by
  obtain ⟨T, hR⟩ := register_yields_closed_rows_gate K hK A hA Wseq gseq hf hg
  refine ⟨T, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, h0, h14, n, hn⟩ := hR R
  refine ⟨εr, δ, Λz, h0, h14, n, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := hn m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hx, N, hB⟩ := hS x₀
  exact ⟨S, hx, N, fun Ab zero =>
    S.closed_rows_of_cut_facts_and_junction_rims N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
