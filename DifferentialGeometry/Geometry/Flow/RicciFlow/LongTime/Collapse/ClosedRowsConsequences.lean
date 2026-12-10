module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SequenceBindings
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedRowsSequenceRealization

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

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem closed_register_with_eventual_decomposition_certificate_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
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
        ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m →
          ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
            M.gX = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
            (∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) ∧
            ∃ Dc : ClosedDecompositionCertificate (Wseq m), Dc.cert.RimProduct ∧
              (Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Wseq m)) ∨
                ((Wseq m).model.boundary (Wseq m).Carrier = ∅ ∧
                  ∃ g' : SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier,
                    SectionalBoundedBelow g' 0)) := by
  obtain ⟨T, hTU, hv, hNb, hcw, hreg, hR⟩ := closed_rows_sequence_head_of_rowsAt K hK A hA
    Wseq gseq hf hg hrowsAt
  refine ⟨T, hTU, hv, hNb, hcw, hreg, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, h0, h14, n, hnt, hn⟩ := hR R
  refine ⟨εr, δ, Λz, h0, h14, n, hnt, fun m hm => ?_⟩
  obtain ⟨M, hM, hne, hS⟩ := hn m hm
  obtain ⟨x₀⟩ := hne
  obtain ⟨S, -, N, -, Rw, -⟩ := hS x₀
  obtain ⟨D⟩ := exists_strongCertificate_of_rows Rw
  have := (hf m).connected
  exact ⟨M, hM, ⟨x₀⟩, fun y => (hS y).imp fun S' h => h.1, D.toClosed.toClosedCertificate,
    D.toClosed.rimProduct, D.raw_or_aux_nonneg (Wseq m)⟩

theorem eventually_closed_decomposition_certificate (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x)
    (hrowsAt : ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
      (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (W : CompactCarrier.{u})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
      (S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz) (N : Collapse.ClosedRowsNumerics R εr),
      Collapse.ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt) →
      ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W),
        Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw)
    (W : ℕ → CompactCarrier.{u}) [hW : ∀ m, ConnectedSpace (W m).Carrier]
    (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier)
    (hseq : ∀ m, (∀ p, CurvatureRadius.curvatureRadius (g m) p ≠ ⊤) ∧
      Collapse.closedCollapseHypotheses (W m) (g m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ Dc : ClosedDecompositionCertificate (W m), Dc.cert.RimProduct := by
  obtain ⟨T, -, -, -, -, ⟨R⟩, hR⟩ := closed_register_with_eventual_decomposition_certificate_of_rows K hK A hA W g
    (fun m => ⟨(hseq m).2.1, hW m⟩) (fun m => (hseq m).2) hrowsAt
  obtain ⟨εr, δ, Λz, -, -, n, -, ht⟩ := hR R
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨-, -, -, -, Dc, hDc, -⟩ := ht m hm
  exact ⟨Dc, hDc⟩

theorem closed_graph_threshold_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x)
    (hrowsAt : ∀ (T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K))
      (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (W : CompactCarrier.{u})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
      (S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz) (N : Collapse.ClosedRowsNumerics R εr),
      Collapse.ClosedCutDecompositionFacts (S.goodCut N.strategy_below N.eps_lt) →
      ∃ Rw : Rows W (Geometrization.GraphPresentation.BoundaryTori.empty W),
        Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) → Collapse.closedCollapseHypotheses W g K A w₀ →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            SectionalBoundedBelow g' 0) :=
  closed_graph_threshold_of_sequence_binding_rimProduct K A
    (fun W _ g hseq => eventually_closed_decomposition_certificate K hK A hA hrowsAt W g hseq)
    fun W _ _ _ D hp =>
      exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct W D hp

theorem closed_static_binding_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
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
                  Collapse.ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw := by
  obtain ⟨T, hTU, hv, hNb, hcw, hreg, hR⟩ := closed_rows_sequence_head_of_rowsAt K hK A hA
    Wseq gseq hf hg hrowsAt
  exact ⟨T, hTU, hv, hNb, hcw, hreg, fun R => ⟨R.stage.chain_numbers,
    R.stage.chain_scaleConstant_le hNb hcw, R.stage.smv_le_scaleConstant hNb hcw,
    R.later.regScale_Cρ, hR R⟩⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
