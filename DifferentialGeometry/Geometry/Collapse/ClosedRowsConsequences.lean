import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionResiduals
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SequenceBindings
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedRowsSequenceRealization
import DifferentialGeometry.Geometry.Collapse.CurvatureScale
import DifferentialGeometry.Geometry.Collapse.GraphManifold
import DifferentialGeometry.Geometry.Collapse.LocalExport.ClosedMemberModel
import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCut
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainNumbers
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainOrientedRowsSource
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsLink
import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
import DifferentialGeometry.Geometry.Collapse.StaticRegisterNbBinding
import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
import DifferentialGeometry.Geometry.Collapse.ClosedFamilyDensity
import DifferentialGeometry.Geometry.Collapse.StaticRegisterThresholdValidityRows
import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
import DifferentialGeometry.Geometry.Fibration.AdjustmentChoice
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Closed
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProductCertificate
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProduct
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Theorem
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Presentation
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereProduct

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem closed_register_with_eventual_decomposition_certificate_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2)))
    (hrowsAt : ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (W : CompactCarrier.{u})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics S)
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
        ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m →
          ∃ M : ClosedModel (Wseq m) (gseq m),
            M.gX = Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
            (∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀) ∧
            ∃ Dc : ClosedDecompositionCertificate (Wseq m), Dc.cert.RimProduct ∧
              (Nonempty (RawGraphPresentation (Wseq m)) ∨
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
  obtain ⟨S, -, N, B, -, Rw, -⟩ := hS x₀
  obtain ⟨D⟩ := exists_strongCertificate_of_rows Rw
  have := (hf m).connected
  exact ⟨M, hM, ⟨x₀⟩, fun y => (hS y).imp fun S' h => h.1, D.toClosed.toClosedCertificate,
    D.toClosed.rimProduct, D.raw_or_aux_nonneg (Wseq m)⟩

theorem eventually_closed_decomposition_certificate (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x)
    (hrowsAt : ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (W : CompactCarrier.{u})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics S)
      (B : ClosedStageBases S),
      ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt) →
      ∃ Rw : Rows W (BoundaryTori.empty W),
        ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw)
    (W : ℕ → CompactCarrier.{u}) [hW : ∀ m, ConnectedSpace (W m).Carrier]
    (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier)
    (hseq : ∀ m, (∀ p, curvatureRadius (g m) p ≠ ⊤) ∧
      closedCollapseHypotheses (W m) (g m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ Dc : ClosedDecompositionCertificate (W m), Dc.cert.RimProduct := by
  obtain ⟨T, -, -, -, -, ⟨R⟩, hR⟩ := closed_register_with_eventual_decomposition_certificate_of_rows K hK A hA W g
    (fun m => ⟨(hseq m).2.1, hW m⟩) (fun m => (hseq m).2) hrowsAt
  obtain ⟨εr, δ, Λz, -, -, n, -, ht⟩ := hR R
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨-, -, -, -, Dc, hDc, -⟩ := ht m hm
  exact ⟨Dc, hDc⟩

theorem closed_graph_threshold_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x)
    (hrowsAt : ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (W : CompactCarrier.{u})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics S)
      (B : ClosedStageBases S),
      ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt) →
      ∃ Rw : Rows W (BoundaryTori.empty W),
        ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            SectionalBoundedBelow g' 0) :=
  closed_graph_threshold_of_sequence_binding_rimProduct K A
    (fun W _ g hseq => eventually_closed_decomposition_certificate K hK A hA hrowsAt W g hseq)
    fun W _ _ _ D hp =>
      exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct W D hp

theorem closed_static_binding_of_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2)))
    (hrowsAt : ∀ (T : ClosedStaticThresholds (earlyDataShared K))
      (R : ClosedStaticRegister (earlyDataShared K) T) (W : CompactCarrier.{u})
      (g : SmoothRiemannianMetric W.model W.Carrier) (M : ClosedModel W g) (δ εr Λz : ℝ)
      (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (N : ClosedRowsNumerics S)
      (B : ClosedStageBases S),
      ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt) →
      ∃ Rw : Rows W (BoundaryTori.empty W),
        ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw) :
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
          ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m),
            M.gX = Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
            ∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
              ∃ N : ClosedRowsNumerics S, ∃ B : ClosedStageBases S,
                ClosedCutDecompositionFacts (S.goodCut B N.strategy_below N.eps_lt) ∧
                ∃ Rw : Rows (Wseq m) (BoundaryTori.empty (Wseq m)),
                  ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw := by
  obtain ⟨T, hTU, hv, hNb, hcw, hreg, hR⟩ := closed_rows_sequence_head_of_rowsAt K hK A hA
    Wseq gseq hf hg hrowsAt
  exact ⟨T, hTU, hv, hNb, hcw, hreg, fun R => ⟨R.stage.chain_numbers,
    R.stage.chain_scaleConstant_le hNb hcw, R.stage.smv_le_scaleConstant hNb hcw,
    R.later.regScale_Cρ, hR R⟩⟩

end DifferentialGeometry.Geometry.Collapse
