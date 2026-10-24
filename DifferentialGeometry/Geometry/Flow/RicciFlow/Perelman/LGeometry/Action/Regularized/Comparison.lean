import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
import DifferentialGeometry.Geometry.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Comparison.ActionComparison

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D D' : RealTimeInterval}

theorem lRegularizedAction_le_mul_of_metric_le_of_scalar_le
    (S : SolutionOn (I := I) (M := M) D) (U : SolutionOn (I := I) (M := M) D')
    (hS : IsSolutionOn S) (hU : IsSolutionOn U)
    {T R a A : ℝ} (ha : 0 ≤ a)
    (hT : ∀ s ∈ Icc 0 a, T - s ^ 2 ∈ D.carrier)
    (hR : ∀ s ∈ Icc 0 a, R - s ^ 2 ∈ D'.carrier)
    (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (hmetric : ∀ s ∈ Icc 0 a,
      (S.base.metric (T - s ^ 2)).inner (alpha s) (lVelocity alpha s) (lVelocity alpha s) ≤
        A * (U.base.metric (R - s ^ 2)).inner (alpha s) (lVelocity alpha s) (lVelocity alpha s))
    (hscalar : ∀ s ∈ Icc 0 a, S.scalar (T - s ^ 2) (alpha s) ≤ A * U.scalar (R - s ^ 2) (alpha s)) :
    lRegularizedAction S T alpha 0 a ≤ A * lRegularizedAction U R alpha 0 a := by
  have hlam : ∀ t ∈ Icc 0 a, 0 ≤ 2 * t ^ 2 := by
    intro t ht
    positivity
  have hIntLam : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2) volume 0 a := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hST : ContinuousOn (lRegularizedLagrangian S T alpha) (Icc 0 a) := by
    have hmap : ContinuousOn (fun s : ℝ => (T, s)) (Icc 0 a) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hmaps : MapsTo (fun s : ℝ => (T, s)) (Icc 0 a)
        {z : ℝ × ℝ | z.1 - z.2 ^ 2 ∈ D.carrier} := hT
    have hc := (lRegularizedLagrangian_continuousOn_carrier S hS alpha halpha).comp hmap hmaps
    exact hc
  have hUR : ContinuousOn (lRegularizedLagrangian U R alpha) (Icc 0 a) := by
    have hmap : ContinuousOn (fun s : ℝ => (R, s)) (Icc 0 a) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hmaps : MapsTo (fun s : ℝ => (R, s)) (Icc 0 a)
        {z : ℝ × ℝ | z.1 - z.2 ^ 2 ∈ D'.carrier} := hR
    have hc := (lRegularizedLagrangian_continuousOn_carrier U hU alpha halpha).comp hmap hmaps
    exact hc
  have hTint : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℝ) *
          (S.base.metric (T - t ^ 2)).inner (alpha t)
            (lVelocity alpha t) (lVelocity alpha t) +
        2 * t ^ 2 * S.scalar (T - t ^ 2) (alpha t)) volume 0 a := by
    change IntervalIntegrable (lRegularizedLagrangian S T alpha) volume 0 a
    exact hST.intervalIntegrable_of_Icc ha
  have hRint : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℝ) *
          (U.base.metric (R - t ^ 2)).inner (alpha t)
            (lVelocity alpha t) (lVelocity alpha t) +
        2 * t ^ 2 * U.scalar (R - t ^ 2) (alpha t)) volume 0 a := by
    change IntervalIntegrable (lRegularizedLagrangian U R alpha) volume 0 a
    exact hUR.intervalIntegrable_of_Icc ha
  have h := action_le_mul_add_of_metric_le_of_potential_le
    (g₁ := fun t : ℝ => S.base.metric (T - t ^ 2))
    (g₂ := fun t : ℝ => U.base.metric (R - t ^ 2))
    (V₁ := fun t : ℝ => S.scalar (T - t ^ 2))
    (V₂ := fun t : ℝ => U.scalar (R - t ^ 2))
    (γ := alpha) (v := fun t : ℝ => lVelocity (I := I) alpha t)
    (lam := fun t : ℝ => 2 * t ^ 2) (a := 0) (b := a) (A := A) (C := 0)
    ha hlam (fun t ht => hmetric t ht) (fun t ht => by simpa using hscalar t ht)
    hTint hRint hIntLam
  simpa [lRegularizedAction, lRegularizedLagrangian] using h

end DifferentialGeometry.RicciFlow.Perelman
