module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Thurston.ModelAtlas
public import DifferentialGeometry.Geometry.Thurston.Descent
public import DifferentialGeometry.Geometry.Thurston.ModelAtlas.LocalPullback
public import DifferentialGeometry.Geometry.Thurston.Models.CoordinateMetrics

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry
variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space M] [T2Space N]

omit [FiniteDimensional ℝ F] [T2Space N] in
theorem CoordinateModelAtlas.pullback {g : SmoothRiemannianMetric J N}
    {k : CoordinateModel} (hg : CoordinateModelAtlas g k) (f : M ≃ₘ⟮I, J⟯ N) :
    CoordinateModelAtlas (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g f) k := by
  have hmodel : ModelAtlas (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g f) (coordinateModelMetric k) := by
    refine ModelAtlas.pullback_of_localDiffeomorph
      ((coordinateModelAtlas_iff_modelAtlas g k (coordinateModelMetric k)
        (coordinateModelMetric_inner k)).mp hg) f.isLocalDiffeomorph ?_
    intro x v w
    exact (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner g f x v w).symm
  exact (coordinateModelAtlas_iff_modelAtlas (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g f) k
    (coordinateModelMetric k) (coordinateModelMetric_inner k)).mpr hmodel

omit [FiniteDimensional ℝ F] [T2Space N] in
theorem HasThurstonAtlas.pullback {g : SmoothRiemannianMetric J N}
    {k : ThurstonModel} (hg : HasThurstonAtlas g k) (f : M ≃ₘ⟮I, J⟯ N) :
    HasThurstonAtlas (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g f) k := by
  cases k <;> first | exact ModelAtlas.pullback hg f | exact CoordinateModelAtlas.pullback hg f

variable [SigmaCompactSpace M] [SigmaCompactSpace N]

def GeometricStructure.pullback [I.Boundaryless] (G : GeometricStructure J N)
    (f : M ≃ₘ⟮I, J⟯ N) : GeometricStructure I M where
  model := G.model
  metric := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross G.metric f
  complete := DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_pullbackMetricCross
    G.complete f
  atlas := G.atlas.pullback f
  hyperbolic_finite_volume := by
    intro hk
    rw [Analysis.Integration.Measure.riemannianVolumeMeasure_pullback_cross]
    let : MeasurableSpace M := borel M
    let : MeasurableSpace N := borel N
    let : BorelSpace M := ⟨rfl⟩
    let : BorelSpace N := ⟨rfl⟩
    rw [MeasureTheory.Measure.map_apply f.symm.continuous.measurable MeasurableSet.univ]
    exact G.hyperbolic_finite_volume hk

theorem GeometricStructure.pullback_spec [I.Boundaryless] (G : GeometricStructure J N)
    (f : M ≃ₘ⟮I, J⟯ N) :
    (G.pullback f).model = G.model ∧
      (G.pullback f).metric = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross G.metric f ∧
      RiemannianMetricComplete (G.pullback f).metric ∧
      ((G.pullback f).model = .hyperbolic →
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M (G.pullback f).metric Set.univ < ⊤) :=
  ⟨rfl, rfl, (G.pullback f).complete, (G.pullback f).hyperbolic_finite_volume⟩

end DifferentialGeometry.Geometry
