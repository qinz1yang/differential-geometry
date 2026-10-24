import Mathlib.MeasureTheory.Integral.CircleIntegral
import DifferentialGeometry.Geometry.Metric.SourceTangent
import DifferentialGeometry.Geometry.MinimalSurface.ExteriorDiskArea
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDiskTrace
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.Boundary

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Set Manifold MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.MinimalSurface

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem isExteriorSpanningDisk.isSmoothEmbeddedLoop
    {W : Set M} {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : isExteriorSpanningDisk W γ u) :
    IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ := by
  obtain ⟨htrace, -, hemb, -, -, U, hU, himm⟩ := hu
  rw [← htrace]
  exact DifferentialGeometry.Topology.isSmoothEmbeddedLoop_diskBoundary_of_isEmbedding hemb hU himm

end DifferentialGeometry.Geometry.MinimalSurface
