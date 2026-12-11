module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyInteriorRegularity
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.InteriorConstDiskWitness
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDiskCriterion
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDiskAreaDensity
public import DifferentialGeometry.Topology.LoopSpace.SpanningDisk.Basic

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

theorem hasConformalMinimizingInteriorDisk_constLoops
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (q : Q) :
    MinimalSurface.Plateau.HasConformalMinimizingInteriorDisk (I := 𝓘(ℝ, E)) (Q := Q) g
      (regularLoopConst (I := 𝓘(ℝ, E)) (Q := Q) q) := by
  refine MinimalSurface.Plateau.hasConformalMinimizingInteriorDisk_of_isMorreyDisk g (regularLoopConst q)
    (ContinuousMap.const Disk q) ?_
  rw [regularLoopConst_toContinuousLoop]
  simp only [constantLoops]
  exact Geometry.isMorreyDisk_const g q

end DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea
