module

public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential
public import DifferentialGeometry.Topology.Manifold.ClosedDiskExtension
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

@[expose] public section

noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap Filter
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ComplexConjugate ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

def SmoothDiskExtension (u : C(closedDisk, M)) (U : ℂ → M) : Prop :=
  (∀ z : closedDisk, U z = u z) ∧ ∃ N : Set ℂ, IsOpen N ∧
    Metric.closedBall (0 : ℂ) 1 ⊆ N ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U N

variable [IsManifold 𝓘(ℝ, E) ∞ M]

end DifferentialGeometry.Geometry
