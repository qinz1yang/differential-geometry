module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.WeakEquation
public import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.ChartBalance
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Geometry.Metric.Family.ChartHeatRegularity

public section

noncomputable section

open Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Distribution
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Multilinear.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

theorem hasDerivAt_of_chart_weighted_weak_equation
    {μ : Measure (ℝ × E)} [Measure.IsAddHaarMeasure μ]
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    (α : M) {t r : ℝ} {x : M} (hx : x ∈ (chartAt H α).source)
    {S T : Set (ℝ × E)} (hS : IsOpen S) (hST : S ⊆ T)
    (hpoint : (t, extChartAt I α x) ∈ S)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hρ : HasDerivAt
      (fun s => chartDensityOnE (I := I) (g s) α (extChartAt I α x))
      (r * chartDensityOnE (I := I) (g t) α (extChartAt I α x)) t)
    (hweighted : ContDiffOn ℝ 1
      (fun p : ℝ × E => chartDensityOnE (I := I) (g p.1) α p.2 *
        u p.1 ((extChartAt I α).symm p.2)) S)
    (hflux : ∀ i : Fin (Module.finrank ℝ E), ContDiffOn ℝ 1
      (fun p : ℝ × E => chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2) S)
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ T →
      (∫ p in T, (chartDensityOnE (I := I) (g p.1) α p.2 *
        u p.1 ((extChartAt I α).symm p.2)) * fderiv ℝ φ p (1, 0) ∂μ) =
      ∑ i : Fin (Module.finrank ℝ E), ∫ p in T,
        chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2 *
          fderiv ℝ φ p (0, chartModelBasis E i) ∂μ) :
    HasDerivAt (fun s => u s x)
      (laplacian (I := I) (leviCivitaConnection (I := I) (g t)) (g t) (u t) x -
        r * u t x) t := by
  apply hasDerivAt_of_chart_spacetime_heat_balance g u α hx hu hρ
  · exact (hweighted.differentiableOn one_ne_zero _ hpoint).differentiableAt
      (hS.mem_nhds hpoint)
  · intro i
    exact ((hflux i).differentiableOn one_ne_zero _ hpoint).differentiableAt
      (hS.mem_nhds hpoint)
  · exact fderiv_eq_sum_of_weak_equation_on_superset Finset.univ hS hST
      (1, 0) (fun i => (0, chartModelBasis E i)) hweighted (fun i _ => hflux i)
      hweak _ hpoint

theorem hasDerivAt_of_metricFamilySmoothOn_chart_weak_equation
    {μ : Measure (ℝ × E)} [Measure.IsAddHaarMeasure μ]
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D g) {J : Set ℝ} (hJ : IsOpen J)
    (hJreg : J ⊆ D.regular) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (α : M) {t r : ℝ} (ht : t ∈ J) {x : M}
    (hx : x ∈ (chartAt H α).source) {T : Set (ℝ × E)}
    (hT : J ×ˢ interior (extChartAt I α).target ⊆ T)
    (hρ : HasDerivAt
      (fun s => chartDensityOnE (I := I) (g s) α (extChartAt I α x))
      (r * chartDensityOnE (I := I) (g t) α (extChartAt I α x)) t)
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ T →
      (∫ p in T, (chartDensityOnE (I := I) (g p.1) α p.2 *
        u p.1 ((extChartAt I α).symm p.2)) * fderiv ℝ φ p (1, 0) ∂μ) =
      ∑ i : Fin (Module.finrank ℝ E), ∫ p in T,
        chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2 *
          fderiv ℝ φ p (0, chartModelBasis E i) ∂μ) :
    HasDerivAt (fun s => u s x)
      (laplacian (I := I) (leviCivitaConnection (I := I) (g t)) (g t) (u t) x -
        r * u t x) t := by
  have hxext : x ∈ (extChartAt I α).source := by
    rwa [extChartAt_source_eq_chartAt_source (I := I)]
  have hxtarget : extChartAt I α x ∈ interior (extChartAt I α).target := by
    rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    exact (extChartAt I α).map_source hxext
  have huslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨ht, mem_univ y⟩)
  apply hasDerivAt_of_chart_weighted_weak_equation (μ := μ) g u α hx
    (hJ.prod isOpen_interior) hT ⟨ht, hxtarget⟩ huslice hρ
  · exact (DifferentialGeometry.Geometry.Metric.Family.chartDensity_mul_scalar_contDiffOn_of_metricFamilySmoothOn hg hJreg hu α).of_le
      (by simp)
  · intro i
    exact (DifferentialGeometry.Geometry.Metric.Family.chartVossWeylIntegrand_contDiffOn_of_metricFamilySmoothOn hg hJreg
      hJ.uniqueDiffOn hu α i).of_le (by simp)
  · exact hweak

end DifferentialGeometry.Analysis.Parabolic
