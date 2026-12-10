module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

public section

set_option autoImplicit false

noncomputable section

open Filter

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem chartChristoffel_eq_of_metric_eventuallyEq
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      g₁.inner y v w = g₂.inner y v w)
    (i j k : Fin (Module.finrank ℝ E)) :
    ChartBridge.Christoffel.chartChristoffel g₁ x i j k (extChartAt I x x) =
      ChartBridge.Christoffel.chartChristoffel g₂ x i j k (extChartAt I x x) := by
  have hchart := continuousAt_extChartAt_symm (I := I) x
  unfold ContinuousAt at hchart
  rw [extChartAt_to_inv] at hchart
  have hGram (a b : Fin (Module.finrank ℝ E)) :
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE g₁ x a b =ᶠ[𝓝 (extChartAt I x x)] DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE g₂ x a b := by
    filter_upwards [hchart hmetric] with y hy
    exact hy _ _
  have hGramPoint : DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g₁ x x = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g₂ x x := by
    ext a b
    exact hmetric.self_of_nhds _ _
  have hInv : chartInvGramMatrix g₁ x x = chartInvGramMatrix g₂ x x :=
    congrArg (fun A => A⁻¹) hGramPoint
  have hpartial (a b c : Fin (Module.finrank ℝ E)) :
      partialDeriv a (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE g₁ x b c) (extChartAt I x x) =
        partialDeriv a (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE g₂ x b c) (extChartAt I x x) := by
    exact congrArg (fun D : E →L[ℝ] ℝ => D (chartModelBasis E a)) (hGram b c).fderiv_eq
  simp only [ChartBridge.chartChristoffel_def, extChartAt_to_inv, hInv, hpartial]

theorem covDerivAlong_eq_of_metric_eventuallyEq
    (g₁ g₂ : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hmetric : ∀ᶠ y in 𝓝 (γ t), ∀ v w : TangentSpace I y,
      g₁.inner y v w = g₂.inner y v w) :
    Derivative.CovariantDerivativeAlong.covDerivAlong g₁ γ V t =
      Derivative.CovariantDerivativeAlong.covDerivAlong g₂ γ V t := by
  have hcontraction (v w : E) :
      chartChristoffelContraction g₁ (γ t) v w (extChartAt I (γ t) (γ t)) =
        chartChristoffelContraction g₂ (γ t) v w (extChartAt I (γ t) (γ t)) := by
    simp only [chartChristoffelContraction_def,
      chartChristoffel_eq_of_metric_eventuallyEq g₁ g₂ (γ t) hmetric]
  simp only [Derivative.CovariantDerivativeAlong.covDerivAlong_def,
    chartCovDerivAlong_def, chartCurve_def, hcontraction]

end Connection
end Geometry
end DifferentialGeometry
