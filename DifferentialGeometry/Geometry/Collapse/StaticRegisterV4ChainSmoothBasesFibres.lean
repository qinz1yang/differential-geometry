import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSmoothBases
import DifferentialGeometry.Geometry.Fibration.ActualStageChainSmoothBasesFibres

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem closed_fibre_domain5_R74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (st : Fin 3)
    {w₀ : BlockSpace (fun _ : CGPTag S.F.family.toLocalChartPacketsC14.toLocalChartFamily
      S.F.family.toLocalChartPacketsC14.zero => ℝ²)}
    (hw₀ : w₀ ∈ S.chain.toChain.markedBase_BAS st) :
    {p | p ∈ gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets st ∧
        S.toE_RGC.toRowsSource_RGC.stageMap st p = S.chain.toChain.Θ_BAS st w₀} =
      {p | p ∈ gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets st ∧
        S.chain.toChain.stageMap_BAS st p = w₀} :=
  S.smoothBases74.fibre_domain5_R74 st hw₀

end DifferentialGeometry.Geometry.Collapse
