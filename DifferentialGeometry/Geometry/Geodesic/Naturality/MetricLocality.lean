module

public import DifferentialGeometry.Geometry.Geodesic.Equation.Basic

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Multilinear.Coordinates

namespace DifferentialGeometry.Geometry.Geodesic.Naturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chartChristoffel_eq_of_metric_eventuallyEq
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      g₁.inner y v w = g₂.inner y v w)
    (i j k : Fin (Module.finrank ℝ E)) :
    Connection.ChartBridge.Christoffel.chartChristoffel g₁ x i j k (extChartAt I x x) =
      Connection.ChartBridge.Christoffel.chartChristoffel g₂ x i j k (extChartAt I x x) := by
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
  simp only [Connection.ChartBridge.chartChristoffel_def, extChartAt_to_inv, hInv, hpartial]

theorem hasGeodesicEquationAt_iff_of_metric_eventuallyEq
    (g₁ g₂ : SmoothRiemannianMetric I M) {γ : ℝ → M} {t : ℝ}
    (hmetric : ∀ᶠ x in 𝓝 (γ t), ∀ v w : TangentSpace I x,
      g₁.inner x v w = g₂.inner x v w) :
    Equation.HasGeodesicEquationAt g₁ γ t ↔ Equation.HasGeodesicEquationAt g₂ γ t := by
  have hcontraction (v : E) :
      Equation.chartChristoffelContraction g₁ (γ t) v v (extChartAt I (γ t) (γ t)) =
        Equation.chartChristoffelContraction g₂ (γ t) v v (extChartAt I (γ t) (γ t)) := by
    simp only [Equation.chartChristoffelContraction_def,
      chartChristoffel_eq_of_metric_eventuallyEq g₁ g₂ (γ t) hmetric]
  simp only [Equation.HasGeodesicEquationAt, hcontraction]

theorem isGeodesicOn_iff_of_metric_eventuallyEq
    (g₁ g₂ : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ}
    (hmetric : ∀ t ∈ s, ∀ᶠ x in 𝓝 (γ t), ∀ v w : TangentSpace I x,
      g₁.inner x v w = g₂.inner x v w) :
    Equation.IsGeodesicOn g₁ γ s ↔ Equation.IsGeodesicOn g₂ γ s := by
  apply forall₂_congr
  intro t ht
  exact hasGeodesicEquationAt_iff_of_metric_eventuallyEq g₁ g₂ (hmetric t ht)

end DifferentialGeometry.Geometry.Geodesic.Naturality
