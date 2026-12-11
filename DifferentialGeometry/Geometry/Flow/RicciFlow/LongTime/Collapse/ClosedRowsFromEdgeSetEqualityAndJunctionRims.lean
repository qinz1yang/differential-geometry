module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsAtGoodCut
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromExits
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainCutDecomposition

public section

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_closed_rows_and_rimProduct_certificate_of_remainingRowExits (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : Collapse.ClosedRowsNumerics R εr,
              Collapse.RemainingRowExits S (S.goodCut N.strategy_below N.eps_lt) →
                ∃ Rw : Rows (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m)),
                  Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw ∧
                  Nonempty (StrongCertificate (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m))) := by
  refine (register_yields_fdcFacts K hK A hA Wseq gseq hf hg).elim fun T hT => ?_
  refine ⟨T, fun R => ?_⟩
  refine (hT.2.2.2 R).elim fun εr hεr => ?_
  refine hεr.elim fun δ hδ => ?_
  refine hδ.elim fun Λz hΛz => ?_
  refine ⟨εr, δ, Λz, hΛz.1, hΛz.2.1, ?_⟩
  refine hΛz.2.2.elim fun n hn => ?_
  refine ⟨n, fun m hm => ?_⟩
  refine (hn m hm).elim fun M hM => ?_
  refine ⟨M, hM.1, fun x₀ => ?_⟩
  refine (hM.2 x₀).elim fun S hS => ?_
  refine hS.2.1.elim fun N => ?_
  exact ⟨S, hS.1, N, fun Hrows =>
    Collapse.exists_rows_link_of_numerics S N hS.2.2 Hrows⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

end

end

section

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
  (hεr : εr < 1 / 2) (A : Collapse.SmoothStageBases S) (zero : Collapse.ZeroDomainExit S)

end At

end ClosedChainOrientedRowsSource

theorem register_yields_closed_rows_and_strongCertificate_of_exits (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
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
              (edge : Collapse.EdgeCutExitWithCharts
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero))
              (cf : CircleCutFacts (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).cut)
              (faces : Collapse.JunctionFaceExitWithCharts
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero)
                (S.slimCutExit N.strategy_below N.eps_lt Ab zero X) edge
                (S.circleCutExitOfFacts N.strategy_below N.eps_lt Ab zero edge cf)),
              Collapse.JunctionRimExitWithCharts (S.closedStagesAt N.strategy_below N.eps_lt Ab zero)
                (S.slimCutExit N.strategy_below N.eps_lt Ab zero X) edge
                (S.circleCutExitOfFacts N.strategy_below N.eps_lt Ab zero edge cf) faces →
              ∃ Rw : Rows (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m)),
                Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw ∧
                Nonempty (StrongCertificate (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m))) := by
  exact Exists.elim
    (exists_closed_rows_and_rimProduct_certificate_of_remainingRowExits K hK A hA Wseq gseq hf hg) fun T hR =>
    ⟨T, fun R => Exists.elim (hR R) fun εr hδ => Exists.elim hδ fun δ hΛz =>
      Exists.elim hΛz fun Λz hεr =>
      ⟨εr, δ, Λz, hεr.1, hεr.2.1, Exists.elim hεr.2.2 fun n hn =>
        ⟨n, fun m hm => Exists.elim (hn m hm) fun M hM =>
          ⟨M, hM.1, fun x₀ => Exists.elim (hM.2 x₀) fun S hS =>
            ⟨S, hS.1, Exists.elim hS.2 fun N hB =>
              ⟨N, fun Ab zero X edge cf faces rims => hB
                (S.remaining_row_exits_of_slim_exit N.strategy_below N.eps_lt
                  Ab zero X edge cf faces rims)⟩⟩⟩⟩⟩⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

end

end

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
  (hεr : εr < 1 / 2) (A : Collapse.SmoothStageBases S) (zero : Collapse.ZeroDomainExit S)

end At

end ClosedChainOrientedRowsSource

theorem register_yields_closed_rows_gate (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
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
              (hE : (S.goodCut N.strategy_below N.eps_lt).edgeSet =
                Collapse.gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1 ∩
                  (S.chain.toStageChainWithPlanes.cutQ 1 ⁻¹'
                      (S.goodCut N.strategy_below N.eps_lt).C₂ ∩
                    {p | S.toE.toRowsSource.height p ≤ R.edgeLevel}))
              (cf : CircleCutFacts
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).cut)
              (faces : Collapse.JunctionFaceExitWithCharts
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero)
                (S.slimCutExit N.strategy_below N.eps_lt Ab zero X)
                (S.edgeExitAt N.strategy_below N.eps_lt Ab zero facts hE)
                (S.circleCutExitOfFacts N.strategy_below N.eps_lt Ab zero
                  (S.edgeExitAt N.strategy_below N.eps_lt Ab zero facts hE) cf))
              (rims : JunctionRimFacts
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).A
                (S.closedStagesAt N.strategy_below N.eps_lt Ab zero).cut
                ((S.closedStagesAt N.strategy_below N.eps_lt Ab zero).rows
                  (S.slimCutExit N.strategy_below N.eps_lt Ab zero X)
                  (S.edgeExitAt N.strategy_below N.eps_lt Ab zero facts hE)
                  (S.circleCutExitOfFacts N.strategy_below N.eps_lt Ab zero
                    (S.edgeExitAt N.strategy_below N.eps_lt Ab zero facts hE) cf))),
              (∀ e, CornerDescent faces.facts rims e) →
              (∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) →
              ∃ Rw : Rows (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m)),
                Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw ∧
                Nonempty (StrongCertificate (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m))) := by
  obtain ⟨T, hR⟩ := register_yields_closed_rows_and_strongCertificate_of_exits K hK A hA Wseq gseq hf hg
  refine ⟨T, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, h0, h14, n, hn⟩ := hR R
  refine ⟨εr, δ, Λz, h0, h14, n, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := hn m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hx, N, hB⟩ := hS x₀
  refine ⟨S, hx, N, ?_⟩
  intro Ab zero X facts hE cf faces rims hdesc hrank
  exact hB Ab zero X
    (S.edgeExitAt N.strategy_below N.eps_lt Ab zero facts hE) cf faces
    (Collapse.JunctionRimExitWithCharts.ofCornerData faces rims hdesc hrank)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
