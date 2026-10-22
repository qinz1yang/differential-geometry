import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainConsumersAtDRFCW

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Gate

variable (K : ℕ) (hres : ∀ (T : ClosedThresholdsV4 (earlyDataSharedV4 K))
      (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) (W : CompactCarrier.{0})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (N : ClosedRowsNumericsAt74 S)
      (B : ClosedBases74 S)
      (Htail : ClosedFdcFacts74 (S.goodCut_OCL B N.strategy_below N.eps_lt)),
      ∃ (Ab : SmoothStageBases74 S)
        (X : SlimExit74 (S.stagesAtZ_OCL B N.strategy_below N.eps_lt Ab).A
          (S.stagesAtZ_OCL B N.strategy_below N.eps_lt Ab).cut)
        (hsat : (S.stagesAtZ_OCL B N.strategy_below N.eps_lt Ab).cut.M₃ =
          (S.stagesAtZ_OCL B N.strategy_below N.eps_lt Ab).cut.circleRegion)
        (faces : EDP05HorizontalExitU74 (S.stagesAtZ_OCL B N.strategy_below N.eps_lt Ab)
          (S.zsp04ExitAt_OCL B N.strategy_below N.eps_lt Ab (S.zsp02SmoothExit74 N.eps_lt) X)
          (S.edgeExitAtZ_OCL B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail)
          (S.finalExitAtZ_OCL B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail hsat))
        (rims : JunctionRimFacts74 (S.stagesAtZ_OCL B N.strategy_below N.eps_lt Ab).A
          (S.stagesAtZ_OCL B N.strategy_below N.eps_lt Ab).cut
          ((S.stagesAtZ_OCL B N.strategy_below N.eps_lt Ab).rows
            (S.zsp04ExitAt_OCL B N.strategy_below N.eps_lt Ab (S.zsp02SmoothExit74 N.eps_lt) X)
            (S.edgeExitAtZ_OCL B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail)
            (S.finalExitAtZ_OCL B N.strategy_below N.nb_eq N.cw_eq N.eps_lt Ab Htail hsat))),
        Nonempty (∀ e, CornerDescent74 faces.facts rims e) ∧
          ∀ e, ∃ Kr : CornerRank74 faces.facts rims e, Nonempty (CornerDescended74 Kr))

include hres

theorem closed_rowsAt_all_of_residuals_FCW :
    ∀ (T : ClosedThresholdsV4 (earlyDataSharedV4 K))
      (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) (W : CompactCarrier.{0})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (N : ClosedRowsNumericsAt74 S)
      (B : ClosedBases74 S),
      ClosedFdcFacts74 (S.goodCut_OCL B N.strategy_below N.eps_lt) →
      ∃ Rw : FC39RowsV2 W (BoundaryTori.empty W),
        ClosedRowsLinkAtU74 S B (S.goodCut_OCL B N.strategy_below N.eps_lt) Rw :=
  fun T R W g M δ εr Λz S N B Htail =>
    closed_rowsAt_of_residuals_FCW S N B Htail (hres T R W g M δ εr Λz S N B Htail)

theorem pbr02_certificate_gate_FCW (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      ClosedStrategyRefinesV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)) ∧
      PartialClosedThresholdValidityV4Rows K A Wseq gseq (earlyDataSharedV4 K) T ∧
      T.Nb = maxNb_V4C ∧ T.cw = maxCw_V4C ∧
      Nonempty (ClosedRegisterV4 (earlyDataSharedV4 K) T) ∧
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m →
          ∃ M : ClosedModel (Wseq m) (gseq m),
            M.gX = Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
            (∀ x₀ : M.X, ∃ S : ClosedChainEZRowsSource_RGC K R M δ εr Λz, S.chain.x₀ = x₀) ∧
            ∃ Dc : ClosedDecompositionCertificate (Wseq m), Dc.cert.RimProduct ∧
              (Nonempty (RawGraphPresentation (Wseq m)) ∨
                ((Wseq m).model.boundary (Wseq m).Carrier = ∅ ∧
                  ∃ g' : SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier,
                    SectionalBoundedBelow g' 0)) :=
  pbr02_certificate_atDR_FCW K hK A hA Wseq gseq hf hg
    (closed_rowsAt_all_of_residuals_FCW K hres)

theorem closedSeq_gate_FCW (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x)
    (W : ℕ → CompactCarrier.{0}) [hW : ∀ m, ConnectedSpace (W m).Carrier]
    (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier)
    (hseq : ∀ m, (∀ p, curvatureRadius (g m) p ≠ ⊤) ∧
      closedCollapseHypotheses (W m) (g m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ Dc : ClosedDecompositionCertificate (W m), Dc.cert.RimProduct :=
  closedSeq_atDR_FCW K hK A hA (closed_rowsAt_all_of_residuals_FCW K hres) W g hseq

theorem pbr03_threshold_gate_FCW (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            SectionalBoundedBelow g' 0) :=
  pbr03_threshold_atDR_FCW K hK A hA (closed_rowsAt_all_of_residuals_FCW K hres)

theorem fc44_closed_binding_gate_FCW (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      ClosedStrategyRefinesV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)) ∧
      PartialClosedThresholdValidityV4Rows K A Wseq gseq (earlyDataSharedV4 K) T ∧
      T.Nb = maxNb_V4C ∧ T.cw = maxCw_V4C ∧
      Nonempty (ClosedRegisterV4 (earlyDataSharedV4 K) T) ∧
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T,
        ((∀ j, 0 < (earlyDataSharedV4 K).Ξ j (R.stage.Γ j) ∧ 0 < R.stage.Sig j ∧
            128 * ((earlyDataSharedV4 K).Ξ j (R.stage.Γ j))⁻¹ * R.stage.Sig j ≤ 1 / 5 ∧
            0 ≤ R.stage.e j) ∧
          5 / 3 * (earlyDataSharedV4 K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 < R.stage.c 0 ∧
          R.stage.c 0 ≤ 1 / 512 ∧
          (5 / 3 * (earlyDataSharedV4 K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 * gafCutoffConstant *
              gafDerivativeBound + (earlyDataSharedV4 K).Ξ 0 (R.stage.Γ 0) * gafDerivativeBound +
              R.stage.e 0) < R.stage.c 0 ∧
          R.stage.c 0 ≤ 4 * gafKappa / 5 ∧ R.stage.c 0 ≤ 3 * R.stage.Sig 1 / 10 ∧
          (R.stage.c 0 + (5 / 3 * (earlyDataSharedV4 K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (earlyDataSharedV4 K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0)) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 1 / 512 ∧
          ((5 / 3 * (earlyDataSharedV4 K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (earlyDataSharedV4 K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0) * gafCutoffConstant *
              (gafDerivativeBound + R.stage.c 0) +
              (earlyDataSharedV4 K).Ξ 1 (R.stage.Γ 1) * (gafDerivativeBound + R.stage.c 0) +
              R.stage.e 1 + 2 * R.stage.c 0) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 4 * gafKappa / 5 ∧ R.stage.c 1 ≤ 3 * R.stage.Sig 2 / 10 ∧
          (R.stage.c 1 + (5 / 3 * (earlyDataSharedV4 K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (earlyDataSharedV4 K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1)) < R.stage.c 2 ∧
          R.stage.c 2 ≤ 1 / 512 ∧
          ((5 / 3 * (earlyDataSharedV4 K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (earlyDataSharedV4 K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1) * gafCutoffConstant *
              (gafDerivativeBound + R.stage.c 1) +
              (earlyDataSharedV4 K).Ξ 2 (R.stage.Γ 2) * (gafDerivativeBound + R.stage.c 1) +
              R.stage.e 2 + 2 * R.stage.c 1) < R.stage.c 2) ∧
        100 * (gafDerivativeBound + 1) *
            (1 + gafCutoffConstant + 1 * stageCwAt_V4C R.stage 0 / R.stage.Sig 0) ≤
          closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage ∧
        (∀ j, 2 * stageCwAt_V4C R.stage j / R.stage.Sig j ≤
          closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage / 100) ∧
        closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage * R.later.excl.Δ *
          R.later.scale.Λ < 1 / 10 ^ 6 ∧
        ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
          ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m),
            M.gX = Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
            ∀ x₀ : M.X, ∃ S : ClosedChainEZRowsSource_RGC K R M δ εr Λz, S.chain.x₀ = x₀ ∧
              ∃ N : ClosedRowsNumericsAt74 S, ∃ B : ClosedBases74 S,
                ClosedFdcFacts74 (S.goodCut_OCL B N.strategy_below N.eps_lt) ∧
                ∃ Rw : FC39RowsV2 (Wseq m) (BoundaryTori.empty (Wseq m)),
                  ClosedRowsLinkAtU74 S B (S.goodCut_OCL B N.strategy_below N.eps_lt) Rw :=
  fc44_closed_binding_atDR_FCW K hK A hA Wseq gseq hf hg
    (closed_rowsAt_all_of_residuals_FCW K hres)

end Gate

end DifferentialGeometry.Geometry.Collapse
