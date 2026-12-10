module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauClassicalExistence
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.Defs
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Extinction

namespace DifferentialGeometry.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
theorem diskLocalTension_const (g : SmoothRiemannianMetric I Q) (q : Q) (z : ℂ) :
    diskLocalTension g (fun _ : ℂ => q) z = 0 := by
  have heq (v : ℂ) :
      covDerivAlong g (fun _ : ℝ => q)
        (fun t : ℝ => mfderiv 𝓘(ℝ, ℂ) I (fun _ : ℂ => q) (z + t • v) v) 0 = 0 := by
    have hfield : (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, ℂ) I (fun _ : ℂ => q) (z + t • v) v : TangentSpace I q)) =
        fun _ : ℝ => (0 : TangentSpace I q) :=
      funext fun t => congrArg (fun L : ℂ →L[ℝ] TangentSpace I q => L v) mfderiv_const
    rw [hfield]
    exact covDerivAlong_zero g (fun _ : ℝ => q) 0
  change _ + _ = (0 : TangentSpace I q)
  rw [heq 1, heq Complex.I]
  simp

end DifferentialGeometry.RicciFlow.Extinction.Width
