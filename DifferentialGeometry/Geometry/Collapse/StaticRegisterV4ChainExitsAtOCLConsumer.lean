import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainStagesCutOCL

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem stagesAt_edge_disk_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C) (hεr : εr < 1 / 2)
    (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S)
    (c : (S.closedStagesAt_OCL B hT hεr A zero).cut.edgeBaseOpen) :
    ∃ φ : ClosedCell 2 → M.X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = {x | S.chain.toGaf02ChainE.cutQ_R74 1 x =
          (S.closedStagesAt_OCL B hT hεr A zero).ιedge c.1 ∧
        S.toE_RGC.toRowsSource_RGC.height x ≤ R.edgeLevel_R74} := by
  have hc : (S.closedStagesAt_OCL B hT hεr A zero).ιedge c.1 ∈
      (S.goodCut_OCL B hT hεr).edgeBaseOpen := by
    rw [← (S.closedStagesAt_OCL B hT hεr A zero).cut_edgeOpen]
    exact mem_image_of_mem _ c.2
  obtain ⟨φ, hφ, hr, -⟩ := S.goodCut_edge_disk_OCL B hT hNb hcw hεr hc
  exact ⟨φ, hφ, hr⟩

theorem stagesAt_circle_fibre_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (zero : ZSP02SmoothExit74 S)
    (c : (S.closedStagesAt_OCL B hT hεr A zero).cut.circleBaseOpen) :
    ∃ f : Circle → M.X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧
      range f = S.chain.toGaf02ChainE.cutQ_R74 0 ⁻¹'
        {(S.closedStagesAt_OCL B hT hεr A zero).ιcircle c.1} := by
  have hc : (S.closedStagesAt_OCL B hT hεr A zero).ιcircle c.1 ∈
      (S.goodCut_OCL B hT hεr).circleBaseOpen := by
    rw [← (S.closedStagesAt_OCL B hT hεr A zero).cut_circleOpen]
    exact mem_image_of_mem _ c.2
  exact S.goodCut_circle_fibre_OCL B hT hεr hc

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
