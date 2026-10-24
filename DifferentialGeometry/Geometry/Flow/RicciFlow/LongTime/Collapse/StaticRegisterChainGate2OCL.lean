import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeSetEqOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGateOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGate2OCL
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainGateOCL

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
  (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S)

end At

end ClosedChainEZRowsSource

theorem register_yields_closed_rows_gate2 (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainEZRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : ClosedRowsNumericsAt74 S, ∀ (B : ClosedBases74 S) (Ab : SmoothStageBases74 S)
              (zero : ZSP02SmoothExit74 S)
              (X : SlimExit74 (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut)
              (facts : EdgeCutFacts74
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut)
              (cf : CircleCutFacts74
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut)
              (faces : EDP05HorizontalExitU74
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero)
                (S.zsp04ExitAt B N.strategy_below N.eps_lt Ab zero X)
                (S.edgeExitAt2 B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                (S.fdc03RemainderAt B N.strategy_below N.eps_lt Ab zero
                  (S.edgeExitAt2 B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                  cf))
              (rims : JunctionRimFacts74
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut
                ((S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).rows
                  (S.zsp04ExitAt B N.strategy_below N.eps_lt Ab zero X)
                  (S.edgeExitAt2 B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                  (S.fdc03RemainderAt B N.strategy_below N.eps_lt Ab zero
                    (S.edgeExitAt2 B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero facts)
                    cf))),
              (∀ e, CornerDescent74 faces.facts rims e) →
              (∀ e, ∃ K : CornerRank74 faces.facts rims e, Nonempty (CornerDescended74 K)) →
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
    S.closed_rows_gate2 B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab zero⟩

end DifferentialGeometry.Geometry.Collapse
