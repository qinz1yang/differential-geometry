import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.RingTheory.Derivation.Lie
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import DifferentialGeometry.Geometry.Analytic.ChartIndependenceF3A
import DifferentialGeometry.Geometry.Analytic.ChristoffelBridgeF3A
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Geometry.TensorField.Algebra.Contraction
import DifferentialGeometry.Geometry.TensorField.Coordinates.Expansion
import DifferentialGeometry.Geometry.TensorField.Field
import DifferentialGeometry.Geometry.TensorField.PositiveSemidefinite

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Analytic

open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem metricCoeff_euclideanMetric_refl (ξ η y : E) :
    metricCoeff (euclideanMetric (E := E)) (OpenPartialHomeomorph.refl E) ξ η y =
      inner ℝ ξ η := by
  have hsymm : ((OpenPartialHomeomorph.refl E).symm : E → E) = id := by
    funext x
    simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq]
  unfold metricCoeff
  rw [hsymm, mfderiv_id]
  rfl

theorem isAnalyticMetricOn_euclideanMetric [FiniteDimensional ℝ E] {P : Set E}
    (hP : IsOpen P) :
    IsAnalyticMetricOn (IsManifold.maximalAtlas 𝓘(ℝ, E) ω E) P (euclideanMetric (E := E)) := by
  haveI : IsManifold 𝓘(ℝ, E) ω E := inferInstance
  haveI : IsManifold 𝓘(ℝ, E) ∞ E := inferInstance
  refine (isAnalyticMetricOn_iff_forall_exists
    (isAnalyticCompatibleAtlas_maximalAtlas_omega E P) hP).mpr fun x _ => ?_
  refine ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x, fun ξ η => ?_⟩
  rw [chartAt_self_eq]
  have hconst : metricCoeff (euclideanMetric (E := E)) (OpenPartialHomeomorph.refl E) ξ η =
      fun _ => inner ℝ ξ η := funext (metricCoeff_euclideanMetric_refl ξ η)
  rw [hconst]
  exact analyticAt_const

end DifferentialGeometry.Geometry.Analytic
