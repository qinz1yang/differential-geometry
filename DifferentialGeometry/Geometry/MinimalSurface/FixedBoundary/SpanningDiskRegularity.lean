module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import DifferentialGeometry.Geometry.MinimalSurface.ExteriorDiskArea
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.Boundary

@[expose] public section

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
