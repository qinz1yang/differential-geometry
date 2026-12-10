module

public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.Naturality.Pullback

open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

theorem sectionalBoundedBelowAt_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (x : M) {K : ℝ}
    (hg : Comparison.SectionalBoundedBelowAt g (Φ x) K) :
    Comparison.SectionalBoundedBelowAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) x K := by
  intro v w
  rw [metricRm04Standard_pullbackCross, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  exact hg _ _

theorem sectionalBoundedBelow_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) {K : ℝ}
    (hg : Comparison.SectionalBoundedBelow g K) :
    Comparison.SectionalBoundedBelow (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) K :=
  fun x => sectionalBoundedBelowAt_pullbackMetricCross g Φ x (hg (Φ x))

theorem exists_sectionalBoundedBelow_of_diffeomorph
    (Φ : M ≃ₘ⟮I, J⟯ N) {K : ℝ} (g : SmoothRiemannianMetric J N)
    (hg : Comparison.SectionalBoundedBelow g K) :
    ∃ h : SmoothRiemannianMetric I M, Comparison.SectionalBoundedBelow h K :=
  ⟨DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ, sectionalBoundedBelow_pullbackMetricCross g Φ hg⟩

theorem sectionalBoundedBelowAt_localPull {M N : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
    [TopologicalSpace N]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N)
    (f : M → N)
    (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f)
    (x : M) (K : ℝ) (h : Comparison.SectionalBoundedBelowAt g (f x) K) :
    Comparison.SectionalBoundedBelowAt (localPullMetric g f hf) x K := by
  intro v w
  rw [metricRm04StandardAt_localPullMetric]
  simp only [localPullMetric_inner]
  exact h _ _

end DifferentialGeometry.Geometry.Curvature.Naturality.Pullback

end
