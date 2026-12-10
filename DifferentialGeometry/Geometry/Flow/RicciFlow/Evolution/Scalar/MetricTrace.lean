module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Operator.MetricTraceTimeDerivative
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ScalarTrace
public import DifferentialGeometry.Analysis.Calculus.DifferentialInequalities

public section

set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem scalar_derivWithin_Iic_ge_of_ricci_deriv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {x : M} {t a β : ℝ} (hat : a < t) (B : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (I := I) 2 x)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (S.metric r).inner x v w)
        (-2 * S.ricciAt t x (vec2 v w)) (Icc a t) t)
    (hRic : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivWithinAt (fun r => S.ricciAt r x v)
        (- (1 / 2 : ℝ) * B v) (Icc a t) t)
    (htrace : |metricTracePair0SAt (S.metric t) B| ≤ β) :
    (2 : ℝ) * (S.scalar t x) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) *
        (derivWithin (fun r => S.scalar r x) (Iic t) t + β / 2) := by
  have hd0 := DifferentialGeometry.Geometry.Curvature.scalar_hasDerivWithinAt_of_ricci_deriv
    (g := S.metric) (x := x) (t := t) B
    (by
      intro v w
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using hg v w)
    (by
      intro v
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using hRic v)
  have hd : HasDerivWithinAt (fun r => S.scalar r x)
      (2 * normSq0S (S.metric t) x 2 (S.ricciAt t x) -
        1 / 2 * metricTracePair0SAt (S.metric t) B) (Icc a t) t := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using hd0
  have hnear : Icc a t ∈ 𝓝[≤] t :=
    Icc_mem_nhdsLE hat
  have hderiv := (hd.mono_of_mem_nhdsWithin hnear).derivWithin (uniqueDiffWithinAt_Iic t)
  classical
  let b := Module.finBasis ℝ (TangentSpace I x)
  have htr := metricTracePair0SAt_sq_le_card_mul_normSq0S (S.metric t) b
    (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (S.metric t) x b) (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (S.metric t) x b)
    (S.ricciAt t x)
  simp only [Fintype.card_fin] at htr
  change S.scalar t x ^ 2 ≤ (Module.finrank ℝ E : ℝ) *
    normSq0S (S.metric t) x 2 (S.ricciAt t x) at htr
  have hdim : 0 ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hslope : derivWithin (fun r => S.scalar r x) (Iic t) t =
      2 * normSq0S (S.metric t) x 2 (S.ricciAt t x) -
        metricTracePair0SAt (S.metric t) B / 2 := by
    rw [hderiv]
    ring
  exact DifferentialGeometry.Analysis.two_mul_sq_le_card_mul_slope_add_half_of_trace_bound
    hdim htr htrace hslope

end DifferentialGeometry.RicciFlow
