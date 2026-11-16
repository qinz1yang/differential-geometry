module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedRowsConsequences
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionAllRegisters

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Gate

variable (K : ℕ) (hres : ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (W : CompactCarrier.{0})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics S)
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
          ∀ e, ∃ Kr : CornerRank faces.facts rims e, Nonempty (CornerDescended Kr))

include hres

theorem certificate_gate (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      Nonempty (ClosedStaticRegister (earlyDataShared K) T) ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m →
          ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
            M.gX = Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
            (∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) ∧
            ∃ Dc : ClosedDecompositionCertificate (Wseq m), Dc.cert.RimProduct ∧
              (Nonempty (RawGraphPresentation (Wseq m)) ∨
                ((Wseq m).model.boundary (Wseq m).Carrier = ∅ ∧
                  ∃ g' : SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier,
                    SectionalBoundedBelow g' 0)) :=
  closed_register_with_eventual_decomposition_certificate_of_rows K hK A hA Wseq gseq hf hg
    (closed_rowsAt_all_of_residuals K hres)

theorem closedSeq_gate (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x)
    (W : ℕ → CompactCarrier.{0}) [hW : ∀ m, ConnectedSpace (W m).Carrier]
    (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier)
    (hseq : ∀ m, (∀ p, curvatureRadius (g m) p ≠ ⊤) ∧
      closedCollapseHypotheses (W m) (g m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ Dc : ClosedDecompositionCertificate (W m), Dc.cert.RimProduct :=
  eventually_closed_decomposition_certificate K hK A hA (closed_rowsAt_all_of_residuals K hres) W g hseq

theorem threshold_gate (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            SectionalBoundedBelow g' 0) :=
  closed_graph_threshold_of_rows K hK A hA (closed_rowsAt_all_of_residuals K hres)

theorem closed_binding_gate (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      Nonempty (ClosedStaticRegister (earlyDataShared K) T) ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T,
        ((∀ j, 0 < (earlyDataShared K).Ξ j (R.stage.Γ j) ∧ 0 < R.stage.Sig j ∧
            128 * ((earlyDataShared K).Ξ j (R.stage.Γ j))⁻¹ * R.stage.Sig j ≤ 1 / 5 ∧
            0 ≤ R.stage.e j) ∧
          5 / 3 * (earlyDataShared K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 < R.stage.c 0 ∧
          R.stage.c 0 ≤ 1 / 512 ∧
          (5 / 3 * (earlyDataShared K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 * gafCutoffConstant *
              gafDerivativeBound + (earlyDataShared K).Ξ 0 (R.stage.Γ 0) * gafDerivativeBound +
              R.stage.e 0) < R.stage.c 0 ∧
          R.stage.c 0 ≤ 4 * gafKappa / 5 ∧ R.stage.c 0 ≤ 3 * R.stage.Sig 1 / 10 ∧
          (R.stage.c 0 + (5 / 3 * (earlyDataShared K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (earlyDataShared K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0)) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 1 / 512 ∧
          ((5 / 3 * (earlyDataShared K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (earlyDataShared K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0) * gafCutoffConstant *
              (gafDerivativeBound + R.stage.c 0) +
              (earlyDataShared K).Ξ 1 (R.stage.Γ 1) * (gafDerivativeBound + R.stage.c 0) +
              R.stage.e 1 + 2 * R.stage.c 0) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 4 * gafKappa / 5 ∧ R.stage.c 1 ≤ 3 * R.stage.Sig 2 / 10 ∧
          (R.stage.c 1 + (5 / 3 * (earlyDataShared K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (earlyDataShared K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1)) < R.stage.c 2 ∧
          R.stage.c 2 ≤ 1 / 512 ∧
          ((5 / 3 * (earlyDataShared K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (earlyDataShared K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1) * gafCutoffConstant *
              (gafDerivativeBound + R.stage.c 1) +
              (earlyDataShared K).Ξ 2 (R.stage.Γ 2) * (gafDerivativeBound + R.stage.c 1) +
              R.stage.e 2 + 2 * R.stage.c 1) < R.stage.c 2) ∧
        100 * (gafDerivativeBound + 1) *
            (1 + gafCutoffConstant + 1 * stageCwAt R.stage 0 / R.stage.Sig 0) ≤
          closedStaticScaleConstant (earlyDataShared K) T R.stage ∧
        (∀ j, 2 * stageCwAt R.stage j / R.stage.Sig j ≤
          closedStaticScaleConstant (earlyDataShared K) T R.stage / 100) ∧
        closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.excl.Δ *
          R.later.scale.Λ < 1 / 10 ^ 6 ∧
        ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
          ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
            M.gX = Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
            ∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
              ∃ N : ClosedRowsNumerics S, ∃ B : ClosedStageBases S,
                ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt) ∧
                ∃ Rw : Rows (Wseq m) (BoundaryTori.empty (Wseq m)),
                  ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw :=
  closed_static_binding_of_rows K hK A hA Wseq gseq hf hg
    (closed_rowsAt_all_of_residuals K hres)

end Gate

end DifferentialGeometry.Geometry.Collapse
