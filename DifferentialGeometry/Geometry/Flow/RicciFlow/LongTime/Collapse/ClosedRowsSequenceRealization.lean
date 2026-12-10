module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainCutDecompositionValidity
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem closed_rows_sequence_head_of_rowsAt (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2)))
    (hrowsAt : ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
      (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (W : CompactCarrier.{u})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
      (S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz) (N : Collapse.ClosedRowsNumerics R εr),
      Collapse.ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt) →
      ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W),
        Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      Nonempty (Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
          M.gX = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : Collapse.ClosedRowsNumerics R εr,
              Collapse.ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt) ∧
              ∃ Rw : Rows (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m)),
                Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw := by
  obtain ⟨T, hTU, hv, hNb, hcw, hreg, hR⟩ := register_yields_fdcFacts_head K hK A hA Wseq gseq
    hf hg
  refine ⟨T, hTU, hv, hNb, hcw, hreg, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, h0, h14, n, hnt, hn⟩ := hR R
  refine ⟨εr, δ, Λz, h0, h14, n, hnt, fun m hm => ?_⟩
  obtain ⟨M, hM, hne, hS⟩ := hn m hm
  refine ⟨M, hM, hne, fun x₀ => ?_⟩
  obtain ⟨S, hx, ⟨N⟩, hH⟩ := hS x₀
  exact ⟨S, hx, N, hH.facts _,
    hrowsAt T R (Wseq m) (gseq m) M δ εr Λz S N (hH.facts _)⟩

theorem closed_rows_sequence_head (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2)))
    (hres : ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
      (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (W : CompactCarrier.{0})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
      (S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz) (N : Collapse.ClosedRowsNumerics R εr)
      (Htail : Collapse.ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt)),
      ∃ (Ab : Collapse.SmoothStageBases S)
        (X : SlimExit (S.stagesAtZ N.strategy_below N.eps_lt Ab).A
          (S.stagesAtZ N.strategy_below N.eps_lt Ab).cut)
        (hsat : (S.stagesAtZ N.strategy_below N.eps_lt Ab).cut.M₃ =
          (S.stagesAtZ N.strategy_below N.eps_lt Ab).cut.circleRegion)
        (faces : Collapse.JunctionFaceExitWithCharts (S.stagesAtZ N.strategy_below N.eps_lt Ab)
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
          ∀ e, ∃ Kr : CornerRank faces.facts rims e, Nonempty (CornerDescended Kr)) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      Nonempty (Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
          M.gX = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : Collapse.ClosedRowsNumerics R εr,
              Collapse.ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt) ∧
              ∃ Rw : Rows (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m)),
                Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw :=
  closed_rows_sequence_head_of_rowsAt K hK A hA Wseq gseq hf hg
    fun T R W g M δ εr Λz S N Htail =>
      Collapse.closed_rowsAt_of_residuals S N Htail (hres T R W g M δ εr Λz S N Htail)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
