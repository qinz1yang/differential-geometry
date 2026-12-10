module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedRowsConsequences
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionAllRegisters

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Gate

variable (K : ℕ) (hres : ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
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
          ∀ e, ∃ Kr : CornerRank faces.facts rims e, Nonempty (CornerDescended Kr))

include hres

theorem certificate_gate (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      Nonempty (Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m →
          ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
            M.gX = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
            (∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) ∧
            ∃ Dc : ClosedDecompositionCertificate (Wseq m), Dc.cert.RimProduct ∧
              (Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Wseq m)) ∨
                ((Wseq m).model.boundary (Wseq m).Carrier = ∅ ∧
                  ∃ g' : SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier,
                    SectionalBoundedBelow g' 0)) :=
  closed_register_with_eventual_decomposition_certificate_of_rows K hK A hA Wseq gseq hf hg
    (Collapse.closed_rowsAt_all_of_residuals K hres)

theorem threshold_gate (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) → Collapse.closedCollapseHypotheses W g K A w₀ →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            SectionalBoundedBelow g' 0) :=
  closed_graph_threshold_of_rows K hK A hA (Collapse.closed_rowsAt_all_of_residuals K hres)

theorem closed_binding_gate (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      Nonempty (Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T,
        ((∀ j, 0 < (Collapse.earlyDataShared K).Ξ j (R.stage.Γ j) ∧ 0 < R.stage.Sig j ∧
            128 * ((Collapse.earlyDataShared K).Ξ j (R.stage.Γ j))⁻¹ * R.stage.Sig j ≤ 1 / 5 ∧
            0 ≤ R.stage.e j) ∧
          5 / 3 * (Collapse.earlyDataShared K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 < R.stage.c 0 ∧
          R.stage.c 0 ≤ 1 / 512 ∧
          (5 / 3 * (Collapse.earlyDataShared K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 * Collapse.gafCutoffConstant *
              Collapse.gafDerivativeBound + (Collapse.earlyDataShared K).Ξ 0 (R.stage.Γ 0) * Collapse.gafDerivativeBound +
              R.stage.e 0) < R.stage.c 0 ∧
          R.stage.c 0 ≤ 4 * Collapse.gafKappa / 5 ∧ R.stage.c 0 ≤ 3 * R.stage.Sig 1 / 10 ∧
          (R.stage.c 0 + (5 / 3 * (Collapse.earlyDataShared K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (Collapse.earlyDataShared K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0)) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 1 / 512 ∧
          ((5 / 3 * (Collapse.earlyDataShared K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (Collapse.earlyDataShared K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0) * Collapse.gafCutoffConstant *
              (Collapse.gafDerivativeBound + R.stage.c 0) +
              (Collapse.earlyDataShared K).Ξ 1 (R.stage.Γ 1) * (Collapse.gafDerivativeBound + R.stage.c 0) +
              R.stage.e 1 + 2 * R.stage.c 0) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 4 * Collapse.gafKappa / 5 ∧ R.stage.c 1 ≤ 3 * R.stage.Sig 2 / 10 ∧
          (R.stage.c 1 + (5 / 3 * (Collapse.earlyDataShared K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (Collapse.earlyDataShared K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1)) < R.stage.c 2 ∧
          R.stage.c 2 ≤ 1 / 512 ∧
          ((5 / 3 * (Collapse.earlyDataShared K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (Collapse.earlyDataShared K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1) * Collapse.gafCutoffConstant *
              (Collapse.gafDerivativeBound + R.stage.c 1) +
              (Collapse.earlyDataShared K).Ξ 2 (R.stage.Γ 2) * (Collapse.gafDerivativeBound + R.stage.c 1) +
              R.stage.e 2 + 2 * R.stage.c 1) < R.stage.c 2) ∧
        100 * (Collapse.gafDerivativeBound + 1) *
            (1 + Collapse.gafCutoffConstant + 1 * Collapse.stageCwAt R.stage 0 / R.stage.Sig 0) ≤
          Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage ∧
        (∀ j, 2 * Collapse.stageCwAt R.stage j / R.stage.Sig j ≤
          Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage / 100) ∧
        Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage * R.later.excl.Δ *
          R.later.scale.Λ < 1 / 10 ^ 6 ∧
        ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
          ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
            M.gX = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
            ∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
              ∃ N : Collapse.ClosedRowsNumerics R εr,
                Collapse.ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt) ∧
                ∃ Rw : Rows (Wseq m) (Geometrization.GraphPresentation.BoundaryTori.empty (Wseq m)),
                  Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw :=
  closed_static_binding_of_rows K hK A hA Wseq gseq hf hg
    (Collapse.closed_rowsAt_all_of_residuals K hres)

end Gate

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
