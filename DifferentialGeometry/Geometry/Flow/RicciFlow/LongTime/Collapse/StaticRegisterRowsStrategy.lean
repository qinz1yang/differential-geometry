import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14DensityProducer
import DifferentialGeometry.Geometry.Collapse.StaticRegisterRealization
import DifferentialGeometry.Geometry.Collapse.ClosedDensityFamilyRealization
import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowsStrategy
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.PartialClosedFamilyRealization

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

theorem exists_closed_realization_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2)))
    {D : ClosedEarlyData} (hC : ∀ j, gafGraphConst j ≤ D.C j) :
    ∃ T : ClosedCollapseThresholds D, (∀ m, T.H m = (m : ℝ) + 2) ∧
      T.lc18 ≤ threeSplittingExclusionThreshold.{0, 0} ∧
      PartialClosedFamilyAt K Wseq gseq T ∧
      ∀ (R : ClosedCollapseRegister D T) (δ εr Λz : ℝ), εr < R.later.err.co.ε₀ →
        20 * Λz ≤ R.later.split.T₀ → ∀ m (M : ClosedModel (Wseq m) (gseq m))
        (F : PartialClosedFamilyInstance K R M δ εr Λz),
        PartialClosedRowOuts R F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections := by
  obtain ⟨T, hTU, hH, hlc, hfam⟩ :=
    exists_closed_realization K hK A hA Wseq gseq hf hg (partialRowsStrategy D)
  exact ⟨T, hH, hlc, hfam, fun R _ _ _ hεr hΛz _ _ F =>
    partialRowOuts_of_refines hC hTU R hεr hΛz F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections⟩

end DifferentialGeometry.Geometry.Collapse
