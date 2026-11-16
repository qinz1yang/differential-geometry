module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Fibration.StageChainBasesManifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

theorem submersion_manifold (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    (∀ (y₀ : ↥(S.chain.toChain.finalBase 0)) (p : M.X)
      (hp : p ∈ gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 0),
      type_of% (S.bases74.submersion_manifold_circle y₀ hp)) ∧
    (∀ (y₀ : ↥(S.chain.toChain.finalBase 1)) (p : M.X)
      (hp : p ∈ gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1),
      type_of% (S.bases74.submersion_manifold_edge y₀ hp)) ∧
    (∀ (y₀ : ↥(S.chain.toChain.finalBase 2)) (p : M.X)
      (hp : p ∈ gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 2),
      type_of% (S.bases74.submersion_manifold_slim y₀ hp)) :=
  ⟨fun y₀ _ hp => S.bases74.submersion_manifold_circle y₀ hp,
    fun y₀ _ hp => S.bases74.submersion_manifold_edge y₀ hp,
    fun y₀ _ hp => S.bases74.submersion_manifold_slim y₀ hp⟩

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
