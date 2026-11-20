module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential.Defs
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Geometry.Measure.Area.EuclideanDisk

public section

noncomputable section

open Bundle Manifold DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem diskMapPartial_self (z v : ℂ) :
    diskMapPartial id z v = v := by
  rw [diskMapPartial]
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id z = ContinuousLinearMap.id ℝ ℂ :=
    mfderiv_id
  rw [h]
  exact ContinuousLinearMap.id_apply v

end DifferentialGeometry.Geometry
