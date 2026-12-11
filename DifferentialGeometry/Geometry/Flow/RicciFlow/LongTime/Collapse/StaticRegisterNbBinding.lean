module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterNbBinding
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedDensityRealization

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_partialClosedThresholdValidityRows_nbmax (K : ℕ) (hK : 10 ≤ K)
    (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T,
        Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage =
          100 * ((Collapse.earlyDataShared K).L₀ + 1) * (1 + (Collapse.earlyDataShared K).bcut +
            Collapse.maxNb R.stage * Collapse.maxCw R.stage / R.stage.Sig 0) ∧
        (∀ j, Collapse.stageNbAt R.stage j ≤ T.Nb R.stage ∧ Collapse.stageCwAt R.stage j ≤ T.cw R.stage) ∧
        Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage * R.later.excl.Δ *
          R.later.scale.Λ < 1 / 10 ^ 6 := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := Collapse.earlyDataShared_fields K
  obtain ⟨T, hTU, hH, hlc, hfam⟩ :=
    exists_closed_realization_with_registers K hK A hA Wseq gseq hf hg
      (Collapse.rowsStrategyNbMaxC (Collapse.earlyDataShared K))
  have hb : Collapse.ClosedStrategyBelow T (Collapse.rowsStrategy (Collapse.earlyDataShared K)) :=
    hTU.below.transitive (Collapse.rowsStrategyNbMaxC_below _)
  have hsc : Collapse.ClosedStrategyBelow T (Collapse.scaleStrategy (Collapse.earlyDataShared K)) :=
    hb.transitive ((Collapse.ClosedStaticThresholds.inf_below_left _ _).transitive
      (Collapse.ClosedStaticThresholds.inf_below_left _ _))
  refine ⟨T, ⟨⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, fun m p => ?_, fun _ => hfam⟩,
    hC, Collapse.closedScaleBudget_of_below hsc,
    fun _ _ _ _ hεr hΛz _ _ F => Collapse.closedRowOuts_of_below hC hb F hεr hΛz⟩,
    hTU.Nb_eq, hTU.cw_eq, fun R => ?_⟩
  · rw [hH m]
    exact Collapse.closed_standing_clauses K A Wseq gseq hg m p
  · obtain ⟨h1, h2, h3⟩ := R.scaleConstant_maxNb hTU.Nb_eq hTU.cw_eq
    refine ⟨h1, h2, ?_⟩
    rw [h1]
    exact h3

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
