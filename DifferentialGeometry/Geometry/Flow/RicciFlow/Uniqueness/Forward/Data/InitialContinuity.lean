module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.ChristoffelConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Data.Continuity

public section

open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Coordinates.Frame DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Topology _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

theorem tendsto_forwardUniqueDensity_zero_of_complete_bounded_curvature
    {D₁ D₂ : Analysis.TimeInterval.RealTimeInterval}
    (S₁ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS₁ : IsSolutionOn S₁ D₁) (hS₂ : IsSolutionOn S₂ D₂) {a b C₁ C₂ : ℝ} (hab : a < b)
    (hcarrier₁ : Icc a b ⊆ D₁.carrier) (hcarrier₂ : Icc a b ⊆ D₂.carrier)
    (hregular₁ : Ioc a b ⊆ D₁.regular) (hregular₂ : Ioc a b ⊆ D₂.regular)
    (hcomplete₁ : RiemannianMetricComplete (I := I) (S₁.metric a))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcurv₁ : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (S₁.metric t) x 4 (S₁.rm04 t x) ≤ C₁)
    (hcurv₂ : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (S₂.metric t) x 4 (S₂.rm04 t x) ≤ C₂)
    (hinit : S₁.metric a = S₂.metric a) (x : M) :
    Tendsto (fun t => forwardUniqueDensity S₁.metric S₂.metric t x)
      (𝓝[Ioo a b] a) (𝓝 0) := by
  have hcomplete₂ : RiemannianMetricComplete (I := I) (S₂.metric a) := by
    rw [← hinit]
    exact hcomplete₁
  apply tendsto_forwardUniqueDensity_zero_of_connectionDifferenceSq_tendsto
    S₁ S₂ hS₁ hS₂ hab hcarrier₁ hcarrier₂ hinit x
  apply tendsto_connectionDifferenceSq_zero_of_chartChristoffel
    S₁.metric S₂.metric (S₁.metric a) x
  · intro i j
    have hcont := (hS₁.smoothMetric.coeff_cont x
      (chartBasisVecFiber (I := I) x i x) (chartBasisVecFiber (I := I) x j x))
        a (hcarrier₁ (left_mem_Icc.mpr hab.le))
    simpa only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using (hcont.mono
      (Ioo_subset_Icc_self.trans hcarrier₁)).tendsto
  · exact tendsto_chartChristoffel_left_endpoint_of_complete_bounded_curvature
      S₁ hS₁ hab hcarrier₁ hregular₁ hcomplete₁ hC₁ hcurv₁ x
  · intro i j k
    have h := tendsto_chartChristoffel_left_endpoint_of_complete_bounded_curvature
      S₂ hS₂ hab hcarrier₂ hregular₂ hcomplete₂ hC₂ hcurv₂ x i j k
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, hinit] using h

end DifferentialGeometry.RicciFlow

end
