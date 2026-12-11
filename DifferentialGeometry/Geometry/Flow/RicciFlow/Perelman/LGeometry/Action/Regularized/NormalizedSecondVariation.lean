module

public import DifferentialGeometry.Geometry.Comparison.Variation.EndpointAccelerationGerm
public import DifferentialGeometry.Geometry.Comparison.Variation.EndpointGerms
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.MovingEndsSecondVariation

public section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

theorem hasDerivAt_deriv_lRegularizedAction_div_of_initial_germ
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (f : ℝ → ℝ → M) (hf : Coordinates.IsSmoothVariation (I := I) f)
    (a b : ℝ) (hgeo : IsLRegularizedGeodesicOn S D T (f 0) (uIcc a b))
    {p : M} (hinitial : (fun u ↦ f u a) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ p)
    {beta : ℝ → M} (hterminal : (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta)
    (head : ℝ) :
    HasDerivAt
      (fun u ↦ deriv
        (fun v ↦ (head + lRegularizedAction S T (f v) a b) / (2 * b)) u)
      (lRegularizedIndex S T (f 0)
          (fun s ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u ↦ f u s) 0)
          (fun s ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u ↦ f u s) 0) a b / b +
        (S.metric (T - b ^ 2)).inner (beta 0)
          (covDerivAlong (S.metric (T - b ^ 2)) beta
            (fun u ↦ mfderiv 𝓘(ℝ, ℝ) I beta u (1 : ℝ)) 0)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f 0) b) / (2 * b)) 0 := by
  have ha := centralVariationAcceleration_eq_zero_of_eventually_constant
    (I := I) (S.metric (T - a ^ 2)) f a p hinitial
  have hb := centralVariationAcceleration_eq_of_endpoint_germ
    (I := I) (S.metric (T - b ^ 2)) f b hterminal
  change covDerivAlong (S.metric (T - a ^ 2))
    (fun u ↦ f u a) (fun u ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun v ↦ f v a) u) 0 = 0 at ha
  change covDerivAlong (S.metric (T - b ^ 2))
      (fun u ↦ f u b) (fun u ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun v ↦ f v b) u) 0 =
    covDerivAlong (S.metric (T - b ^ 2)) beta
      (fun u ↦ mfderiv 𝓘(ℝ, ℝ) I beta u (1 : ℝ)) 0 at hb
  have hsecond := lRegularizedAction_second_variation_moving_endpoints
    S hS T f hf a b hgeo
  rw [ha, hb, hterminal.eq_of_nhds] at hsecond
  simp only [map_zero, zero_apply, sub_zero] at hsecond
  have hscaled := hsecond.div_const (2 * b)
  have hfun :
      (fun u ↦ deriv
        (fun v ↦ (head + lRegularizedAction S T (f v) a b) / (2 * b)) u) =
      (fun u ↦ deriv (fun v ↦ lRegularizedAction S T (f v) a b) u / (2 * b)) := by
    funext u
    rw [deriv_div_const, deriv_const_add]
  rw [hfun]
  apply hscaled.congr_deriv
  rw [add_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

end DifferentialGeometry.RicciFlow.Perelman
