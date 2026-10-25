import Mathlib.Analysis.Calculus.Deriv.Comp
import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import DifferentialGeometry.Geometry.Metric.Family.MovingPairing

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open Bundle Filter Set
open scoped Manifold ContDiff _root_.Topology

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Operator

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private lemma tangentCurve_diff
    (gamma : Real → M) (V : ∀ s, TangentSpace I (gamma s)) (s : Real)
    (hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma s)
    (hV : DifferentiableAt Real (chartRepAt (I := I) gamma V s) s) :
    MDifferentiableAt 𝓘(Real, Real) (I.prod 𝓘(Real, E))
      (fun r : Real =>
        (TotalSpace.mk' E (E := TangentSpace I) (gamma r) (V r) :
          TangentBundle I M)) s := by
  rw [mdifferentiableAt_totalSpace]
  refine ⟨?_, ?_⟩
  · simpa only using hgamma
  · let e := trivializationAt E (TangentSpace I : M → Type _) (gamma s)
    have hbase : {r : Real | gamma r ∈ e.baseSet} ∈ 𝓝 s := by
      have hs : gamma s ∈ e.baseSet := by simp [e]
      exact hgamma.continuousAt (e.open_baseSet.mem_nhds hs)
    have hrep : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E)
        (chartRepAt (I := I) gamma V s) s := hV.mdifferentiableAt
    apply hrep.congr_of_eventuallyEq
    filter_upwards [hbase] with r hr
    rw [chartRepAt_apply,
      Bundle.Trivialization.continuousLinearMapAt_apply,
      Bundle.Trivialization.coe_linearMapAt_of_mem _ hr]

private lemma hasDerivAt_diag
    (F : Real × Real → Real) (t : Real)
    (hF : DifferentiableAt Real F (t, t))
    {a b : Real}
    (ha : HasDerivAt (fun s : Real => F (s, t)) a t)
    (hb : HasDerivAt (fun s : Real => F (t, s)) b t) :
    HasDerivAt (fun s : Real => F (s, s)) (a + b) t := by
  have hdiag : HasDerivAt (fun s : Real => F (s, s))
      (fderiv Real F (t, t) (1, 1)) t := by
    change HasDerivAt (F ∘ fun s : Real => (s, s))
      (fderiv Real F (t, t) (1, 1)) t
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : Real => (s, s)) t hF.hasFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_id t))
  have hfirst : HasDerivAt (fun s : Real => F (s, t))
      (fderiv Real F (t, t) (1, 0)) t := by
    change HasDerivAt (F ∘ fun s : Real => (s, t))
      (fderiv Real F (t, t) (1, 0)) t
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : Real => (s, t)) t hF.hasFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_const (x := t) (c := t)))
  have hsecond : HasDerivAt (fun s : Real => F (t, s))
      (fderiv Real F (t, t) (0, 1)) t := by
    change HasDerivAt (F ∘ fun s : Real => (t, s))
      (fderiv Real F (t, t) (0, 1)) t
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : Real => (t, s)) t hF.hasFDerivAt
      ((hasDerivAt_const (x := t) (c := t)).prodMk (hasDerivAt_id t))
  have haf : fderiv Real F (t, t) (1, 0) = a := hfirst.unique ha
  have hbf : fderiv Real F (t, t) (0, 1) = b := hsecond.unique hb
  apply hdiag.congr_deriv
  calc
    fderiv Real F (t, t) (1, 1) =
        fderiv Real F (t, t) ((1, 0) + (0, 1)) := by norm_num
    _ = fderiv Real F (t, t) (1, 0) +
        fderiv Real F (t, t) (0, 1) := by rw [map_add]
    _ = a + b := by rw [haf, hbf]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem lInner_deriv_chart
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (gamma : Real → M)
    (V W : ∀ tau, TangentSpace I (gamma tau)) (tau0 : Real)
    (ht : T - tau0 ∈ D.regular)
    (hgamma_cont : ContinuousAt gamma tau0)
    (hgamma_chart :
      DifferentiableAt Real (chartCurve (I := I) (gamma tau0) gamma) tau0)
    (hV : DifferentiableAt Real (chartRepAt (I := I) gamma V tau0) tau0)
    (hW : DifferentiableAt Real (chartRepAt (I := I) gamma W tau0) tau0) :
    HasDerivAt
      (fun tau : Real =>
        (S.base.metric (T - tau)).inner (gamma tau) (V tau) (W tau))
      (((S.base.metric (T - tau0)).inner (gamma tau0)
          (covDerivAlong (I := I) (S.base.metric (T - tau0)) gamma V tau0)
          (W tau0) +
        (S.base.metric (T - tau0)).inner (gamma tau0) (V tau0)
          (covDerivAlong (I := I) (S.base.metric (T - tau0)) gamma W tau0)) +
        2 * S.ricciAt (T - tau0) (gamma tau0)
          (DifferentialGeometry.Geometry.Curvature.vec2 (V tau0) (W tau0)))
      tau0  := by
  let φ : Real → Real := fun r => T - r
  have hφ : HasDerivAt φ (-1) tau0 := by
    change HasDerivAt ((fun _ : Real => T) - id) (-1) tau0
    simpa using (hasDerivAt_const (x := tau0) (c := T)).sub
      (hasDerivAt_id (x := tau0))
  have hmetric : DifferentiableAt Real
      (fun u : Real => (S.base.metric u).inner (gamma tau0) (V tau0) (W tau0))
      (T - tau0) :=
    (metricDerivAt (I := I) S hS
      (⟨T - tau0, ht⟩ :
        DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (gamma tau0) (V tau0) (W tau0)).differentiableAt
  have h := MetricFamilySmoothOn.hasDerivAt_inner_along_curve_of_chart
    (D := D) (g := S.base.metric) (φ := φ) (c := -1) hS.smoothMetric hφ ht
    gamma V W hgamma_cont hgamma_chart hV hW hmetric
  have hderiv : deriv
      (fun u : Real => (S.base.metric u).inner (gamma tau0) (V tau0) (W tau0))
      (T - tau0) =
      -2 * S.ricciAt (T - tau0) (gamma tau0)
        (DifferentialGeometry.Geometry.Curvature.vec2 (V tau0) (W tau0)) :=
    (metricDerivAt (I := I) S hS
      (⟨T - tau0, ht⟩ :
        DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (gamma tau0) (V tau0) (W tau0)).deriv
  convert h using 1
  · simp only [φ, hderiv]
    ring

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem lInner_deriv
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (gamma : Real → M)
    (V W : ∀ tau, TangentSpace I (gamma tau)) (tau0 : Real)
    (ht : T - tau0 ∈ D.regular)
    (hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma tau0)
    (hV : DifferentiableAt Real (chartRepAt (I := I) gamma V tau0) tau0)
    (hW : DifferentiableAt Real (chartRepAt (I := I) gamma W tau0) tau0) :
    HasDerivAt
      (fun tau : Real =>
        (S.base.metric (T - tau)).inner (gamma tau) (V tau) (W tau))
      (((S.base.metric (T - tau0)).inner (gamma tau0)
          (covDerivAlong (I := I) (S.base.metric (T - tau0)) gamma V tau0)
          (W tau0) +
        (S.base.metric (T - tau0)).inner (gamma tau0) (V tau0)
          (covDerivAlong (I := I) (S.base.metric (T - tau0)) gamma W tau0)) +
        2 * S.ricciAt (T - tau0) (gamma tau0)
          (DifferentialGeometry.Geometry.Curvature.vec2 (V tau0) (W tau0)))
      tau0  := by
  let φ : Real → Real := fun r => T - r
  have hφ : HasDerivAt φ (-1) tau0 := by
    change HasDerivAt ((fun _ : Real => T) - id) (-1) tau0
    simpa using (hasDerivAt_const (x := tau0) (c := T)).sub
      (hasDerivAt_id (x := tau0))
  have hchart : DifferentiableAt Real
      (chartCurve (I := I) (gamma tau0) gamma) tau0 := by
    exact ((mdifferentiableAt_extChartAt
      (I := I) (x := gamma tau0) (mem_chart_source H (gamma tau0))).comp
        tau0 hgamma).differentiableAt
  have hmetric : DifferentiableAt Real
      (fun u : Real => (S.base.metric u).inner (gamma tau0) (V tau0) (W tau0))
      (T - tau0) :=
    (metricDerivAt (I := I) S hS
      (⟨T - tau0, ht⟩ :
        DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (gamma tau0) (V tau0) (W tau0)).differentiableAt
  have h := MetricFamilySmoothOn.hasDerivAt_inner_along_curve
    (D := D) (g := S.base.metric) (φ := φ) (c := -1) hS.smoothMetric hφ ht
    hgamma hV hW hmetric
  have hderiv : deriv
      (fun u : Real => (S.base.metric u).inner (gamma tau0) (V tau0) (W tau0))
      (T - tau0) =
      -2 * S.ricciAt (T - tau0) (gamma tau0)
        (DifferentialGeometry.Geometry.Curvature.vec2 (V tau0) (W tau0)) :=
    (metricDerivAt (I := I) S hS
      (⟨T - tau0, ht⟩ :
        DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (gamma tau0) (V tau0) (W tau0)).deriv
  convert h using 1
  · simp only [φ, hderiv]
    ring

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lRegularizedInner_deriv
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (alpha : Real → M)
    (V W : ∀ s, TangentSpace I (alpha s)) (s : Real)
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s)
    (hV : DifferentiableAt Real (chartRepAt (I := I) alpha V s) s)
    (hW : DifferentiableAt Real (chartRepAt (I := I) alpha W s) s) :
    HasDerivAt
      (fun r : Real =>
        (S.base.metric (T - r ^ 2)).inner (alpha r) (V r) (W r))
      (((S.base.metric (T - s ^ 2)).inner (alpha s)
          (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha V s)
          (W s) +
        (S.base.metric (T - s ^ 2)).inner (alpha s) (V s)
          (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha W s)) +
        4 * s * S.ricciAt (T - s ^ 2) (alpha s)
          (DifferentialGeometry.Geometry.Curvature.vec2 (V s) (W s)))
      s  := by
  let φ : Real → Real := fun r => T - r ^ 2
  have hφ : HasDerivAt φ (-2 * s) s := by
    change HasDerivAt ((fun _ : Real => T) - fun r : Real => r ^ 2) (-2 * s) s
    have hpow : HasDerivAt (fun r : Real => r ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    simpa using (hasDerivAt_const (x := s) (c := T)).sub hpow
  have hmetric : DifferentiableAt Real
      (fun u : Real =>
        (S.base.metric u).inner (alpha s) (V s) (W s)) (T - s ^ 2) :=
    (metricDerivAt (I := I) S hS
      (⟨T - s ^ 2, ht⟩ :
        DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (alpha s) (V s) (W s)).differentiableAt
  have h := MetricFamilySmoothOn.hasDerivAt_inner_along_curve
    (D := D) (g := S.base.metric) (φ := φ) (c := -2 * s)
    hS.smoothMetric hφ ht halpha hV hW hmetric
  have hderiv : deriv
      (fun u : Real => (S.base.metric u).inner (alpha s) (V s) (W s))
      (T - s ^ 2) =
      -2 * S.ricciAt (T - s ^ 2) (alpha s)
        (DifferentialGeometry.Geometry.Curvature.vec2 (V s) (W s)) :=
    (metricDerivAt (I := I) S hS
      (⟨T - s ^ 2, ht⟩ :
        DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (alpha s) (V s) (W s)).deriv
  convert h using 1
  · simp only [φ, hderiv]
    ring

end DifferentialGeometry.RicciFlow.Perelman
