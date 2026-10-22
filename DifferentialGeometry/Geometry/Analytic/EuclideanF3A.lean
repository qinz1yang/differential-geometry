import DifferentialGeometry.Geometry.Analytic.ChristoffelBridgeF3A
import DifferentialGeometry.Geometry.Metric.Euclidean

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Analytic

open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem metricCoeff_euclideanMetric_refl_F3A (ξ η y : E) :
    metricCoeff_F3A (euclideanMetric (E := E)) (OpenPartialHomeomorph.refl E) ξ η y =
      inner ℝ ξ η := by
  have hsymm : ((OpenPartialHomeomorph.refl E).symm : E → E) = id := by
    funext x
    simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq]
  unfold metricCoeff_F3A
  rw [hsymm, mfderiv_id]
  rfl

theorem isAnalyticMetricOn_euclideanMetric_F3A [FiniteDimensional ℝ E] {P : Set E}
    (hP : IsOpen P) :
    IsAnalyticMetricOn_F3A (IsManifold.maximalAtlas 𝓘(ℝ, E) ω E) P (euclideanMetric (E := E)) := by
  haveI : IsManifold 𝓘(ℝ, E) ω E := inferInstance
  haveI : IsManifold 𝓘(ℝ, E) ∞ E := inferInstance
  refine (isAnalyticMetricOn_iff_forall_exists_F3A
    (isAnalyticCompatibleAtlas_maximalAtlas_omega_F3A E P) hP).mpr fun x _ => ?_
  refine ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x, fun ξ η => ?_⟩
  rw [chartAt_self_eq]
  have hconst : metricCoeff_F3A (euclideanMetric (E := E)) (OpenPartialHomeomorph.refl E) ξ η =
      fun _ => inner ℝ ξ η := funext (metricCoeff_euclideanMetric_refl_F3A ξ η)
  rw [hconst]
  exact analyticAt_const

end DifferentialGeometry.Geometry.Analytic
