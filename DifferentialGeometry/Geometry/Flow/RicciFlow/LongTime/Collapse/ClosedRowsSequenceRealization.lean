module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainCutDecompositionValidity
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated

public section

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

theorem closed_rows_sequence_head_of_rowsAt (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2)))
    (hrowsAt : ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (W : CompactCarrier.{u})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics R εr)
      (B : ClosedStageBases S),
      ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt) →
      ∃ Rw : Rows W (BoundaryTori.empty W),
        ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      Nonempty (ClosedStaticRegister (earlyDataShared K) T) ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
          M.gX = Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : ClosedRowsNumerics R εr, ∃ B : ClosedStageBases S,
              ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt) ∧
              ∃ Rw : Rows (Wseq m) (BoundaryTori.empty (Wseq m)),
                ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw := by
  obtain ⟨T, hTU, hv, hNb, hcw, hreg, hR⟩ := register_yields_fdcFacts_head K hK A hA Wseq gseq
    hf hg
  refine ⟨T, hTU, hv, hNb, hcw, hreg, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, h0, h14, n, hnt, hn⟩ := hR R
  refine ⟨εr, δ, Λz, h0, h14, n, hnt, fun m hm => ?_⟩
  obtain ⟨M, hM, hne, hS⟩ := hn m hm
  refine ⟨M, hM, hne, fun x₀ => ?_⟩
  obtain ⟨S, hx, ⟨N⟩, hH⟩ := hS x₀
  exact ⟨S, hx, N, S.bases74, (hH S.bases74).facts _,
    hrowsAt T R (Wseq m) (gseq m) M δ εr Λz S N S.bases74 ((hH S.bases74).facts _)⟩

theorem closed_rows_sequence_head (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2)))
    (hres : ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (W : CompactCarrier.{0})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics R εr)
      (B : ClosedStageBases S)
      (Htail : ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt)),
      ∃ (Ab : SmoothStageBases S)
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
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      Nonempty (ClosedStaticRegister (earlyDataShared K) T) ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
          M.gX = Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : ClosedRowsNumerics R εr, ∃ B : ClosedStageBases S,
              ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt) ∧
              ∃ Rw : Rows (Wseq m) (BoundaryTori.empty (Wseq m)),
                ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw :=
  closed_rows_sequence_head_of_rowsAt K hK A hA Wseq gseq hf hg
    fun T R W g M δ εr Λz S N B Htail =>
      closed_rowsAt_of_residuals S N B Htail (hres T R W g M δ εr Λz S N B Htail)

end DifferentialGeometry.Geometry.Collapse
