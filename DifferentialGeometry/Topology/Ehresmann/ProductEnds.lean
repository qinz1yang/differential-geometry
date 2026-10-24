import DifferentialGeometry.Topology.Connected.TwoComponentPartition
import DifferentialGeometry.Topology.Ehresmann.ProductHeight
import DifferentialGeometry.Topology.Manifold.IntervalReflection
import DifferentialGeometry.Topology.Connected.ProductBoundary

noncomputable section
open Set Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Ehresmann

theorem exists_intervalProduct_with_labeled_ends
    {E F H G W B M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace W] [ChartedSpace H W]
    [TopologicalSpace B] [ChartedSpace G B] [CompactSpace B] [Nonempty B]
    [TopologicalSpace M] [T2Space M]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [BoundarylessManifold J B]
    (D : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞)
    (ι : W → M) (hι : Continuous ι) (hinj : Function.Injective ι)
    (S₀ S₁ : Set M) (hS₀ : IsPreconnected S₀) (hS₁ : IsPreconnected S₁)
    (hbdy : ι '' I.boundary W = S₀ ∪ S₁) :
    ∃ D' : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞,
      range (fun p : B ↦ ι (D' (p, 0))) = S₀ ∧
      range (fun p : B ↦ ι (D' (p, 1))) = S₁ :=
  DifferentialGeometry.Topology.exists_interval_product_with_labeled_ends D ι hι hinj
    S₀ S₁ hS₀ hS₁ hbdy

end DifferentialGeometry.Topology.Ehresmann
