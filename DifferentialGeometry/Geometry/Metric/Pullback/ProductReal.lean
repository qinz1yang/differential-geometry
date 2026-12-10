module

public import DifferentialGeometry.Geometry.Metric.Pullback.Euclidean
public import DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates

public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem pullbackMetric_euclidean_translation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c : E) :
    Diffeomorph.pullbackMetric (euclideanMetric (E := E))
      (Topology.translateDiffeomorph c) = euclideanMetric := by
  have hd (x : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (Topology.translateDiffeomorph c) x = ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun y : E => y + c) x = ContinuousLinearMap.id ℝ E
    exact ((hasFDerivAt_id x).add_const c).fderiv
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetric_inner, hd, euclideanMetric_inner, euclideanMetric_inner]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem pullbackMetricCross_prod_real_translation
    (g : SmoothRiemannianMetric I M) (c : ℝ) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g.prod (euclideanMetric (E := ℝ)))
      ((Diffeomorph.refl I M ∞).prodCongr (Topology.translateDiffeomorph c)) =
        g.prod (euclideanMetric (E := ℝ)) := by
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    Diffeomorph.pullbackMetric_prodCongr, Diffeomorph.pullbackMetric_refl,
    Diffeomorph.pullbackMetric_euclidean_translation]

theorem pullbackMetricCross_prod_real_reflection
    (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g.prod (euclideanMetric (E := ℝ)))
      ((Diffeomorph.refl I M ∞).prodCongr
        (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv.toDiffeomorph) =
      g.prod (euclideanMetric (E := ℝ)) := by
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    Diffeomorph.pullbackMetric_prodCongr, Diffeomorph.pullbackMetric_refl,
    DifferentialGeometry.Geometry.Metric.Pullback.pullbackMetric_euclidean]

end DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
