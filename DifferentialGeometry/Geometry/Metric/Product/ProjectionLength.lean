import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Projection
import DifferentialGeometry.Geometry.Measure.Area.SpanningArea

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.RicciFlow.Extinction.CurveShortening
open DifferentialGeometry.RicciFlow.Extinction.Width
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [T2Space Q] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace Q] [T2Space Q]
  [I.Boundaryless] in
theorem loopLength_projection_le_productCurve_length
    (g : SmoothRiemannianMetric I Q) (c : ProductCurve Q) (lambda t : ℝ)
    (_hlambda : 0 < lambda) (gamma : ContinuousFreeLoop Q)
    (hgamma : ∀ z, gamma z = c.projection z t)
    (hc : c.SmoothOn (I := I) {t}) :
    loopLength g gamma ≤ c.length (fun _ => g) lambda t := by
  have hlift : loopLift gamma = fun x => c.projection.lift x t := by
    funext x
    simp only [loopLift]
    exact hgamma (x : RicciFlow.Surgery.Topology.Circle)
  have hspeed_cont : Continuous (fun x => c.speed (fun _ => g) lambda x t) := by
    have hsq1 : Continuous (fun x => c.projection.speed (fun _ => g) x t ^ 2) :=
      (CurveMap.speed_sq_contDiff (fun _ => g) c.projection {t} hc.1 t
        (mem_singleton t)).continuous
    have hderiv : ContDiff ℝ ∞ (fun x => deriv (fun z => c.y z t) x) :=
      ProductCurve.y_deriv_contDiff c hc t (mem_singleton t)
    have hsq2 : Continuous (fun x => lambda ^ 2 * deriv (fun z => c.y z t) x ^ 2) :=
      (contDiff_const.mul (hderiv.pow 2)).continuous
    have hsum : Continuous (fun x =>
        c.projection.speed (fun _ => g) x t ^ 2 +
          lambda ^ 2 * deriv (fun z => c.y z t) x ^ 2) := hsq1.add hsq2
    have hfun : (fun x => c.speed (fun _ => g) lambda x t) = fun x =>
        Real.sqrt (c.projection.speed (fun _ => g) x t ^ 2 +
          lambda ^ 2 * deriv (fun z => c.y z t) x ^ 2) := by
      funext x
      rw [← ProductCurve.speed_sq_add c (fun _ => g) lambda x t,
        Real.sqrt_sq (c.speed_nonneg (fun _ => g) lambda x t)]
    rw [hfun]
    exact hsum.sqrt
  have hlen : c.length (fun _ => g) lambda t =
      ∫ x in Icc (0 : ℝ) 1, c.speed (fun _ => g) lambda x t := by
    rw [ProductCurve.length, ProductCurve.integral,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
    simp
  rw [loopLength_eq_integral_curveSpeed, hlift, hlen]
  refine MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _)
    (hspeed_cont.continuousOn.integrableOn_Icc) (Filter.Eventually.of_forall fun x => ?_)
  exact ProductCurve.projection_speed_le c (fun _ => g) lambda x t

end DifferentialGeometry.Geometry
