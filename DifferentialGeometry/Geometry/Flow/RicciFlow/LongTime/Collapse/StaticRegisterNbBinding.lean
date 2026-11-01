import DifferentialGeometry.Geometry.Collapse.StaticRegisterRows
import DifferentialGeometry.Geometry.Collapse.StaticRegisterNbBinding
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedDensityRealization

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem exists_partialClosedThresholdValidityRows_nbmax (K : ℕ) (hK : 10 ≤ K)
    (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T,
        closedStaticScaleConstant (earlyDataShared K) T R.stage =
          100 * ((earlyDataShared K).L₀ + 1) * (1 + (earlyDataShared K).bcut +
            maxNb R.stage * maxCw R.stage / R.stage.Sig 0) ∧
        (∀ j, stageNbAt R.stage j ≤ T.Nb R.stage ∧ stageCwAt R.stage j ≤ T.cw R.stage) ∧
        closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.excl.Δ *
          R.later.scale.Λ < 1 / 10 ^ 6 := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := earlyDataShared_fields K
  obtain ⟨T, hTU, hH, hlc, hfam⟩ :=
    exists_closed_realization_with_registers K hK A hA Wseq gseq hf hg
      (rowsStrategyNbMaxC (earlyDataShared K))
  have hb : ClosedStrategyBelow T (rowsStrategy (earlyDataShared K)) :=
    hTU.below.transitive (rowsStrategyNbMaxC_below _)
  have hsc : ClosedStrategyBelow T (scaleStrategy (earlyDataShared K)) :=
    hb.transitive ((ClosedStaticThresholds.inf_below_left _ _).transitive
      (ClosedStaticThresholds.inf_below_left _ _))
  refine ⟨T, ⟨⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, fun m p => ?_, fun _ => hfam⟩,
    hC, closedScaleBudget_of_below hsc,
    fun _ _ _ _ hεr hΛz _ _ F => closedRowOuts_of_below hC hb F hεr hΛz⟩,
    hTU.Nb_eq, hTU.cw_eq, fun R => ?_⟩
  · rw [hH m]
    exact closed_standing_clauses K A Wseq gseq hg m p
  · obtain ⟨h1, h2, h3⟩ := R.scaleConstant_maxNb hTU.Nb_eq hTU.cw_eq
    refine ⟨h1, h2, ?_⟩
    rw [h1]
    exact h3

end DifferentialGeometry.Geometry.Collapse
