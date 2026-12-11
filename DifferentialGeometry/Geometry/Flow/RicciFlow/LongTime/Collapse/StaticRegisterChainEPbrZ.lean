module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsE
public import DifferentialGeometry.Geometry.Collapse.ClosedChainRowsGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedChainRowsSourceRealization

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_closedStaticRegister_with_rows_source (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      Nonempty (Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
          M.gX = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ := by
  obtain ⟨T, hTU, hv, hNb, hcw, hR⟩ :=
    exists_closedFamily_with_oriented_chain K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hv, hNb, hcw, Collapse.exists_closedStaticRegister _ T, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := ht m hm
  exact ⟨M, M.metric_eq, hne, hS⟩

theorem closed_collapse_threshold_or_counterexample_sequence (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x)
    (Good : CompactCarrier.{u} → Prop) :
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) → Collapse.closedCollapseHypotheses W g K A w₀ → Good W) ∨
    ∃ (Wseq : ℕ → CompactCarrier.{u})
      (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier),
      (∀ m, Boundary.ClosedMemberFacts (Wseq m) ∧ (∀ p, CurvatureRadius.curvatureRadius (gseq m) p ≠ ⊤) ∧
        Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2)) ∧
        ¬ Good (Wseq m)) ∧
      ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
        Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
        Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
        Nonempty (Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) ∧
        ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
          ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
            ∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ := by
  by_cases h : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) → Collapse.closedCollapseHypotheses W g K A w₀ → Good W
  · exact Or.inl h
  right
  obtain ⟨W, hW, g, hseq⟩ := Collapse.exists_closed_standing_sequence_of_no_threshold K A Good h
  have hf : ∀ m, Boundary.ClosedMemberFacts (W m) := fun m => ⟨(hseq m).2.1.1, hW m⟩
  obtain ⟨T, hTU, hv, -, -, hreg, hR⟩ :=
    exists_closedStaticRegister_with_rows_source K hK A hA W g hf (fun m => (hseq m).2.1)
  refine ⟨W, g, fun m => ⟨hf m, (hseq m).1, (hseq m).2.1, (hseq m).2.2.1⟩, T, hTU, hv, hreg,
    fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, -, hne, hS⟩ := ht m hm
  exact ⟨M, hne, hS⟩

theorem exists_closedStaticRegister_with_stage_bounds (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      Nonempty (Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T,
        (∀ j, R.stage.Sig j < (Collapse.earlyDataShared K).Ξ j (R.stage.Γ j) / 10000 ∧
          0 ≤ Collapse.stageCwAt R.stage j) ∧
        R.stage.c 2 < Collapse.registerCadj K ∧ R.stage.c 2 < 1 / 1000 ∧ R.stage.c 2 < 1 / 100000 ∧
        (1 + 2 * Collapse.cgpProfileBound) * (5 / 4 * R.stage.c 2) < 1 / 1000 ∧
        100 * (Collapse.gafDerivativeBound + 1) *
            (1 + Collapse.gafCutoffConstant + 1 * Collapse.stageCwAt R.stage 0 / R.stage.Sig 0) ≤
          Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage ∧
        (∀ j, 2 * Collapse.stageCwAt R.stage j / R.stage.Sig j ≤
          Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage / 100) ∧
        Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage * R.later.excl.Δ *
          R.later.scale.Λ < 1 / 10 ^ 6 ∧
        R.later.err.co.ε < 1 ∧ R.later.circle.γc < 1 / 100 ∧ R.later.circle.βc < 1 / 100000 ∧
        ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
          ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
            ∀ x₀ : M.X, ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ := by
  obtain ⟨T, hTU, hv, hNb, hcw, hreg, hR⟩ := exists_closedStaticRegister_with_rows_source K hK A hA Wseq gseq hf hg
  have hb := hTU.below
  refine ⟨T, hTU, hv, hreg, fun R => ?_⟩
  obtain ⟨-, -, -, hsig, hcwn⟩ := R.stage.choice
  obtain ⟨hc1, hc2, hc3, hc4⟩ := R.stage.c_two_bounds
  obtain ⟨-, hγc, hβc⟩ := R.collar_le hb
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨fun j => ⟨hsig j, hcwn j⟩, hc1, hc2, hc3, hc4,
    R.stage.chain_scaleConstant_le hNb hcw, R.stage.smv_le_scaleConstant hNb hcw,
    R.later.regScale_Cρ, (R.eps_lt hb).2, hγc, hβc, εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, -, hne, hS⟩ := ht m hm
  exact ⟨M, hne, hS⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
