import DifferentialGeometry.Geometry.Collapse.StaticRegisterRows
import DifferentialGeometry.Geometry.Collapse.StaticRegisterWholeSupportCount
import DifferentialGeometry.Geometry.Collapse.StaticRegisterWholeSupportCountInstance
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterRows

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] instMetricNC14I_CNTb

attribute [local instance] instChartedNC14I_CNTb

attribute [local instance] instMetricCC14I_CNTb

theorem exists_partialClosedThresholdValidityRows_wholeCounts (K : ℕ) (hK : 10 ≤ K)
    (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      ∀ (R : ClosedStaticRegister (earlyDataShared K) T) (δ εr Λz : ℝ) (m : ℕ)
        (M : ClosedModel (Wseq m) (gseq m)) (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz) (i : M.X),
        (circleSupportCentres F.family.toLocalChartFamily i).ncard +
            (edgeSupportCentres F.family.toLocalChartFamily i).ncard +
            (slimSupportCentres F.family.toLocalChartFamily i).ncard +
            (zeroMeetingList F.family.zero i 10).ncard ≤ (earlyDataShared K).N := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := earlyDataShared_fields K
  obtain ⟨T, hTU, hH, hlc, hfam, hsc, hrows⟩ :=
    exists_closed_realization_with_rows K hK A hA Wseq gseq hf hg hC
  refine ⟨T, ⟨⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, fun m p => ?_, fun _ => hfam⟩,
    hC, hsc, fun R δ εr Λz hεr hΛz m M F => hrows R δ εr Λz hεr hΛz m M F⟩,
    fun R δ εr Λz m M F i =>
      ((F.wholeSupportCounts hN hTU.below.below_partialRows).2.1 i).2.2⟩
  rw [hH m]
  exact closed_standing_clauses K A Wseq gseq hg m p

end DifferentialGeometry.Geometry.Collapse
