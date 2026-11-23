module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRows
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainNumbers
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedDensityRealization

@[expose] public section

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

theorem exists_partialClosedThresholdValidityRows_nbcw (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
        T.Nb = sharedNb ∧ T.cw = sharedCw := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := earlyDataShared_fields K
  obtain ⟨T, hTU, hH, hlc, hfam⟩ :=
    exists_closed_realization_with_registers K hK A hA Wseq gseq hf hg
      (rowsStrategyNb (earlyDataShared K))
  have hb : ClosedStrategyBelow T
      (rowsStrategy (earlyDataShared K)) :=
    hTU.below.transitive (rowsStrategyNb_below _)
  have hsc : ClosedStrategyBelow T
      (scaleStrategy (earlyDataShared K)) :=
    hb.transitive ((ClosedStaticThresholds.inf_below_left _ _).transitive
      (ClosedStaticThresholds.inf_below_left _ _))
  refine ⟨T, ⟨⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, fun m p => ?_, fun _ => hfam⟩,
    hC, closedScaleBudget_of_below hsc,
    fun _ _ _ _ hεr hΛz _ _ F => closedRowOuts_of_below hC hb F hεr hΛz⟩,
    hTU.Nb_eq, hTU.cw_eq⟩
  rw [hH m]
  exact closed_standing_clauses K A Wseq gseq hg m p

end DifferentialGeometry.Geometry.Collapse
