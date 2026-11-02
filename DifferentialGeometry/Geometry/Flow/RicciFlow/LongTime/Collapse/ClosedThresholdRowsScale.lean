import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowsStrategy
import DifferentialGeometry.Geometry.Collapse.ClosedRowsScaleStrategy
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.PartialClosedFamilyRealization

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem exists_closed_realization_with_scale_budget_and_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2)))
    {D : ClosedEarlyData} (hC : ∀ j, gafGraphConst j ≤ D.C j) :
    ∃ T : ClosedCollapseThresholds D, (∀ m, T.H m = (m : ℝ) + 2) ∧
      T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0} ∧
      PartialClosedFamilyAt K Wseq gseq T ∧
      (∀ R : ClosedCollapseRegister D T, ClosedScaleBudget R) ∧
      ∀ (R : ClosedCollapseRegister D T) (δ εr Λz : ℝ), εr < R.later.err.co.ε₀ →
        20 * Λz ≤ R.later.split.T₀ → ∀ m (M : ClosedModel (Wseq m) (gseq m))
        (F : PartialClosedFamilyInstance K R M δ εr Λz),
        PartialClosedRowOuts R F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections := by
  obtain ⟨T, hTU, hH, hlc, hfam⟩ :=
    exists_closed_realization K hK A hA Wseq gseq hf hg (partialRowsScaleStrategy D)
  exact ⟨T, hH, hlc, hfam, closedScaleBudget_of_refines hTU, fun R _ _ _ hεr hΛz _ _ F =>
    partialRowOuts_of_refines hC hTU.partialRows_of_refines R hεr hΛz F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections⟩

end DifferentialGeometry.Geometry.Collapse
