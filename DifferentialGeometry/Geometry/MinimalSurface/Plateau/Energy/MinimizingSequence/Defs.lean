module

public import Mathlib.Topology.Order.IsLUB
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk

@[expose] public section

noncomputable section

open Bundle Manifold DifferentialGeometry Filter Set MeasureTheory ContinuousMap
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def riemannianDiskEnergy (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : closedDisk → M) : ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z

def weaklyMonotoneDiskCompetitors (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M) :
    Set C(closedDisk, M) :=
  {u | DiskWeakJordanTrace γ u ∧ ∃ L : ℝ≥0, ∀ z w : closedDisk,
    riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w}

end DifferentialGeometry.Geometry

end
