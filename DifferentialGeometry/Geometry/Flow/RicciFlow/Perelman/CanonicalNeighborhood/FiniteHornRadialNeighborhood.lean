module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]

theorem finiteHorn_eventually_mem_subend (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W)
    (H : FiniteHorn g) {w : ℕ → W}
    (hw : Tendsto (fun n => (w n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint))
    (i : ℕ) : ∀ᶠ n in atTop, w n ∈ H.subend i := by
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H i
  have hnear := hw.eventually (Metric.ball_mem_nhds H.endpoint hdelta)
  exact hnear.mono (fun n hn => hball (w n) hn)

end DifferentialGeometry.Geometry.Neck.FiniteHorn
