module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterStaged
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedDensityRealization
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRows
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainNumbers

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

theorem exists_partialClosedThresholdValidityRows_staged (K : ℕ) (hK : 10 ≤ K)
    (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      T.Nb = Collapse.sharedNb ∧ T.cw = Collapse.sharedCw ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T,
        R.later.circle.βc < R.later.circle.γc / 1000 ∧ 3 * R.later.circle.βc ≤ R.β 2 ∧
        R.later.excl.β₂ < R.later.circle.γc / 1000 ∧
        R.β 3 ≤ Collapse.threeSplittingExclusionThreshold.{0, 0} := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := Collapse.earlyDataShared_fields K
  obtain ⟨T, hTU, hH, hlc, hfam⟩ :=
    exists_closed_realization_with_registers K hK A hA Wseq gseq hf hg
      (Collapse.rowsStrategyNb (Collapse.earlyDataShared K)).withCollarβ₂
  have hcap : Collapse.ClosedStrategyBelow T (Collapse.rowsStrategyNb (Collapse.earlyDataShared K)).withCollarβ₂ :=
    hTU.below
  have hb : Collapse.ClosedStrategyBelow T (Collapse.rowsStrategy (Collapse.earlyDataShared K)) :=
    (hcap.transitive (Collapse.ClosedStaticThresholds.withCollarβ₂_below _)).transitive
      (Collapse.rowsStrategyNb_below _)
  have hsc : Collapse.ClosedStrategyBelow T (Collapse.scaleStrategy (Collapse.earlyDataShared K)) :=
    hb.transitive ((Collapse.ClosedStaticThresholds.inf_below_left _ _).transitive
      (Collapse.ClosedStaticThresholds.inf_below_left _ _))
  refine ⟨T, ⟨⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, fun m p => ?_, fun _ => hfam⟩,
    hC, Collapse.closedScaleBudget_of_below hsc,
    fun _ _ _ _ hεr hΛz _ _ F => Collapse.closedRowOuts_of_below hC hb F hεr hΛz⟩,
    hTU.Nb_eq, hTU.cw_eq, fun R => ⟨R.later.βc_lt_γc, R.three_mul_βc_le_β_two,
    R.β₂_lt_γc_of_below hcap, ?_⟩⟩
  · rw [hH m]
    exact Collapse.closed_standing_clauses K A Wseq gseq hg m p
  · rw [R.β_three]
    exact (R.later.β₃_lt.trans_le hlc).le

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
