module

public import DifferentialGeometry.Geometry.MinimalSurface.Width.CanonicalClass
public import DifferentialGeometry.Geometry.MinimalSurface.Width.ComparisonLimit
public import DifferentialGeometry.Topology.LoopSpace.PositiveClassHomologyNaturality

public section

noncomputable section

universe u

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Geometry.MinimalSurface.Width

open DifferentialGeometry.Topology.Manifold.Background

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [SimplyConnectedSpace M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [SimplyConnectedSpace N]

theorem canonicalWidth_le_liminf_of_integralHomologyMap
    (g : ℝ → SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel N)
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N) (f : C(M, N))
    (hdegree : Topology.integralHomologyMap 3 f (Topology.ThreeManifold.fundamentalClass oM) = Topology.ThreeManifold.fundamentalClass oN)
    {t : ℝ} (ell : ℝ → ℝ) (hell : Tendsto ell (𝓝[<] t) (𝓝 1))
    (hlip : ∀ᶠ s in 𝓝[<] t, 0 ≤ ell s ∧ ∀ x y,
      riemannianEDistOf h (f x) (f y) ≤
        ENNReal.ofReal (ell s) * riemannianEDistOf (g s) x y) :
    ENNReal.ofReal (canonicalWidth h oN) ≤
      liminf (fun s => ENNReal.ofReal (canonicalWidth (g s) oM)) (𝓝[<] t) :=
  classWidth_le_liminf_of_lipschitzComparison g h
    (Topology.positiveFreeContractibleClass oM) (Topology.positiveFreeContractibleClass oN)
    (fun _ => f) ell hell
    (Eventually.of_forall fun _ =>
      DifferentialGeometry.Topology.LoopSpace.positiveFreeContractibleClass_natural_of_integralHomologyMap oM oN f hdegree)
    hlip

end DifferentialGeometry.Geometry.MinimalSurface.Width
