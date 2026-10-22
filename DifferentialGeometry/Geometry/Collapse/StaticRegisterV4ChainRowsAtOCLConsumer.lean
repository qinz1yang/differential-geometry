import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainCoverAtOCL

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem stagesAt_regions_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S) :
    IsCompact (S.closedStagesAt_OCL B hT hεr A zero).cut.slimSet ∧
      M.ψ '' S.chain.zeroUnion_ZSP35 ∪ (S.closedStagesAt_OCL B hT hεr A zero).cut.slimSet ∪
        (S.closedStagesAt_OCL B hT hεr A zero).cut.M₂ = univ := by
  have hF := S.goodCut_facts_OCL B hT hεr
  rw [S.slimSet_at_OCL B hT hεr A zero, S.M₂_at_OCL B hT hεr A zero,
    ← image_union, ← image_union, hF.2.2.1]
  exact ⟨hF.2.1.image M.ψ.continuous, image_univ_of_surjective M.ψ.toEquiv.surjective⟩

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
