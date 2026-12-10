module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterWholeSupportCountInstance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterRows

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] Collapse.LocalChartAtlas.instMetricN Collapse.LocalChartAtlas.instChartedN Collapse.LocalChartAtlas.instMetricC

theorem exists_partialClosedThresholdValidityRows_wholeCounts (K : ℕ) (hK : 10 ≤ K)
    (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      ∀ (R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) (δ εr Λz : ℝ) (m : ℕ)
        (M : Boundary.ClosedModel (Wseq m) (gseq m)) (F : Collapse.ClosedFamilyInstanceAtRegister K R M δ εr Λz) (i : M.X),
        (Collapse.circleSupportCentres F.family.toLocalChartFamily i).ncard +
            (Collapse.edgeSupportCentres F.family.toLocalChartFamily i).ncard +
            (Collapse.slimSupportCentres F.family.toLocalChartFamily i).ncard +
            (Collapse.zeroMeetingList F.family.zero i 10).ncard ≤ (Collapse.earlyDataShared K).N := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := Collapse.earlyDataShared_fields K
  obtain ⟨T, hTU, hH, hlc, hfam, hsc, hrows⟩ :=
    exists_closed_realization_with_rows K hK A hA Wseq gseq hf hg hC
  refine ⟨T, ⟨⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, fun m p => ?_, fun _ => hfam⟩,
    hC, hsc, fun R δ εr Λz hεr hΛz m M F => hrows R δ εr Λz hεr hΛz m M F⟩,
    fun R δ εr Λz m M F i =>
      ((F.wholeSupportCounts hN hTU.below.below_partialRows).2.1 i).2.2⟩
  rw [hH m]
  exact Collapse.closed_standing_clauses K A Wseq gseq hg m p

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
