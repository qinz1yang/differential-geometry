import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCorners
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromExits
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageEdgeComponentModels
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunction
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedRowsFromJunctionRimExit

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
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (zero : ZeroDomainExit S)

end At

end ClosedChainOrientedRowsSource

theorem register_yields_closed_rows_gate (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : ClosedRowsNumerics S, ∀ (B : ClosedStageBases S) (Ab : SmoothStageBases S)
              (zero : ZeroDomainExit S)
              (X : SlimExit (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut)
              (facts : EdgeCutFacts
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut)
              (hE : (S.goodCut B N.strategy_below N.eps_lt).edgeSet =
                gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1 ∩
                  (S.chain.toStageChainWithPlanes.cutQ 1 ⁻¹'
                      (S.goodCut B N.strategy_below N.eps_lt).C₂ ∩
                    {p | S.toE.toRowsSource.height p ≤ R.edgeLevel}))
              (cf : CircleCutFacts
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut)
              (faces : JunctionFaceExitWithCharts
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero)
                (S.slimCutExit B N.strategy_below N.eps_lt Ab zero X)
                (S.edgeExitAt B N.strategy_below N.eps_lt Ab zero facts hE)
                (S.circleCutExitOfFacts B N.strategy_below N.eps_lt Ab zero
                  (S.edgeExitAt B N.strategy_below N.eps_lt Ab zero facts hE) cf))
              (rims : JunctionRimFacts
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).cut
                ((S.closedStagesAt B N.strategy_below N.eps_lt Ab zero).rows
                  (S.slimCutExit B N.strategy_below N.eps_lt Ab zero X)
                  (S.edgeExitAt B N.strategy_below N.eps_lt Ab zero facts hE)
                  (S.circleCutExitOfFacts B N.strategy_below N.eps_lt Ab zero
                    (S.edgeExitAt B N.strategy_below N.eps_lt Ab zero facts hE) cf))),
              (∀ e, CornerDescent faces.facts rims e) →
              (∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) →
              ∃ Rw : Rows (Wseq m) (BoundaryTori.empty (Wseq m)),
                ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw ∧
                Nonempty (StrongCertificate (Wseq m) (BoundaryTori.empty (Wseq m))) := by
  obtain ⟨T, hR⟩ := register_yields_closed_rows_and_strongCertificate_of_exits K hK A hA Wseq gseq hf hg
  refine ⟨T, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, h0, h14, n, hn⟩ := hR R
  refine ⟨εr, δ, Λz, h0, h14, n, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := hn m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hx, N, hB⟩ := hS x₀
  refine ⟨S, hx, N, ?_⟩
  intro B Ab zero X facts hE cf faces rims hdesc hrank
  exact hB B Ab zero X
    (S.edgeExitAt B N.strategy_below N.eps_lt Ab zero facts hE) cf faces
    (JunctionRimExitWithCharts.ofCornerData faces rims hdesc hrank)

end DifferentialGeometry.Geometry.Collapse
