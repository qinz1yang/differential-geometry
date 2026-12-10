module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Metric.UnitTangent.Projection
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.Width


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

theorem intervalIntegral_comp_lift_mul_deriv_eq (sigma : SmoothWeaklyMonotoneCircleMap)
    (F : ℝ → ℝ) (hF : Continuous F) (hper : Function.Periodic F 1) :
    (∫ x in (0 : ℝ)..1, F (sigma.lift x) * deriv (sigma.lift) x) =
      ∫ y in (0 : ℝ)..1, F y := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (sigma.lift) (deriv (sigma.lift) x) x :=
    fun x _ => (sigma.smooth_lift.differentiable (by simp) x).hasDerivAt
  have hcont : ContinuousOn (deriv (sigma.lift)) (uIcc (0 : ℝ) 1) :=
    (sigma.smooth_lift.continuous_deriv (by simp)).continuousOn
  have hmain := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1) hderiv hcont hF
  have hinc : sigma.lift 1 = sigma.lift 0 + 1 := by simpa using sigma.increment 0
  rw [hinc] at hmain
  simp only [Function.comp_apply] at hmain
  rw [hmain]
  simpa using hper.intervalIntegral_add_eq (sigma.lift 0) 0

end DifferentialGeometry.RicciFlow.Extinction.Width
