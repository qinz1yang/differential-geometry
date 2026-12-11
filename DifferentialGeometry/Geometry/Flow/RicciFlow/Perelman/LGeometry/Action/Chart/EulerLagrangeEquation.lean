module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.ForceRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Basic
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Christoffel
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Inverse
public import DifferentialGeometry.Geometry.Geodesic.PhaseField
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear (chartCoordCLM)
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lGramPair_deriv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (p : M)
    (u q : Real → E) (r : Real) (q' z : E)
    (ht : T - r ^ 2 ∈ D.regular)
    (hy : u r ∈ interior (extChartAt I p).target)
    (hu : HasDerivAt u (q r) r) (hq : HasDerivAt q q' r) :
    HasDerivAt
      (fun s ↦ inner Real
        (Family.Gram.chartGramOp (I := I) (S.family D) p (T - s ^ 2, u s) (q s)) z)
      (inner Real
          (Family.Gram.chartGramOp (I := I) (S.family D) p (T - r ^ 2, u r)
            (q' + chartChristoffelContraction (I := I)
              (S.metric (T - r ^ 2)) p (q r) (q r) (u r))) z +
        inner Real
          (Family.Gram.chartGramOp (I := I) (S.family D) p (T - r ^ 2, u r) (q r))
          (chartChristoffelContraction (I := I)
            (S.metric (T - r ^ 2)) p (q r) z (u r)) +
        4 * r * S.ricciAt (T - r ^ 2)
          ((extChartAt I p).symm (u r))
          (vec2 (trivFromE (I := I) p ((extChartAt I p).symm (u r)) (q r))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r)) z))) r := by
  let w : Real → E × E := fun s ↦ (u s, q s)
  let wz : Real → E × E := fun s ↦ (u s, z)
  let alpha : Real → M := lPhaseCurve (I := I) p w
  let A : ∀ s, TangentSpace I (alpha s) := lPhaseVelocity (I := I) p w
  let Z : ∀ s, TangentSpace I (alpha s) := lPhaseVelocity (I := I) p wz
  let g := S.metric (T - r ^ 2)
  have htarget : ∀ᶠ s in nhds r, u s ∈ (extChartAt I p).target :=
    hu.continuousAt.eventually
      ((isOpen_extChartAt_target (I := I) p).mem_nhds (interior_subset hy))
  have hsource : alpha r ∈ (chartAt H p).source := by
    have hext : alpha r ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target (interior_subset hy)
    simpa only [extChartAt_source] using hext
  have hbase : alpha r ∈
      (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hsource
  have halpha : MDifferentiableAt (modelWithCornersSelf Real Real) I alpha r := by
    simpa only [alpha, w] using
      lPhaseCurve_mdiff (I := I) p w r hu.differentiableAt hy
  have hAdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha A r) r := by
    simpa only [alpha, A, w] using
      lPhaseVelocity_diff (I := I) p w r hu.differentiableAt hq.differentiableAt hy
  have hconst : HasDerivAt (fun _ : Real ↦ z) 0 r := hasDerivAt_const r z
  have hZdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha Z r) r := by
    have hz :=
      lPhaseVelocity_diff (I := I) p wz r hu.differentiableAt hconst.differentiableAt hy
    refine hz.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)
    rfl
  have hcurve_eq : AlongCurve.chartCurve (I := I) p alpha =ᶠ[nhds r] u := by
    filter_upwards [htarget] with s hs
    exact (extChartAt I p).right_inv hs
  have hA_eq : chartRepAtBase (I := I) p alpha A =ᶠ[nhds r] q := by
    filter_upwards [htarget] with s hs
    have hssrc : alpha s ∈ (chartAt H p).source := by
      have hext : alpha s ∈ (extChartAt I p).source :=
        (extChartAt I p).map_target hs
      simpa only [extChartAt_source] using hext
    have hsbase : alpha s ∈
        (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hssrc
    exact (trivializationAt E (TangentSpace (I)) (p)).continuousLinearMapAt_symmL (R := ℝ) hsbase (q s)
  have hZ_eq : chartRepAtBase (I := I) p alpha Z =ᶠ[nhds r]
      (fun _ : Real ↦ z) := by
    filter_upwards [htarget] with s hs
    have hssrc : alpha s ∈ (chartAt H p).source := by
      have hext : alpha s ∈ (extChartAt I p).source :=
        (extChartAt I p).map_target hs
      simpa only [extChartAt_source] using hext
    have hsbase : alpha s ∈
        (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hssrc
    exact (trivializationAt E (TangentSpace (I)) (p)).continuousLinearMapAt_symmL (R := ℝ) hsbase z
  have hcovA : covDerivAlong (I := I) g alpha A r =
      trivFromE (I := I) p (alpha r)
        (q' + chartChristoffelContraction (I := I) g p
          (q r) (q r) (u r)) := by
    have hinv := Derivative.covDeriv_chartAt (I := I) g alpha A r p
      halpha hsource hAdiff
    rw [chartCovDerivAlong_def, hA_eq.deriv_eq, hq.deriv,
      hcurve_eq.deriv_eq, hu.deriv, hA_eq.eq_of_nhds,
      hcurve_eq.eq_of_nhds] at hinv
    exact hinv.symm
  have hcovZ : covDerivAlong (I := I) g alpha Z r =
      trivFromE (I := I) p (alpha r)
        (chartChristoffelContraction (I := I) g p
          (q r) z (u r)) := by
    have hinv := Derivative.covDeriv_chartAt (I := I) g alpha Z r p
      halpha hsource hZdiff
    rw [chartCovDerivAlong_def, hZ_eq.deriv_eq, hconst.deriv,
      hcurve_eq.deriv_eq, hu.deriv, hZ_eq.eq_of_nhds,
      hcurve_eq.eq_of_nhds, zero_add] at hinv
    exact hinv.symm
  have hmove := lRegularizedInner_deriv (I := I) S hS T alpha A Z r ht
    halpha hAdiff hZdiff
  refine (hmove.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [htarget] with s hs
    rw [Family.Gram.chartGramOp_inner]
    rfl
  · rw [hcovA, hcovZ]
    rw [show alpha r = (extChartAt I p).symm (u r) from rfl]
    simp only [A, Z, w, wz, lPhaseVelocity, lPhaseCurve]
    have hgramA :
        (S.metric (T - r ^ 2)).inner ((extChartAt I p).symm (u r))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r))
              (q' + chartChristoffelContraction (I := I) g p
                (q r) (q r) (u r)))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r)) z) =
          inner Real
            (Family.Gram.chartGramOp (I := I) (S.family D) p (T - r ^ 2, u r)
              (q' + chartChristoffelContraction (I := I) g p
                (q r) (q r) (u r))) z := by
      exact (Family.Gram.chartGramOp_inner (I := I) (S.family D) p (T - r ^ 2, u r)
        (q' + chartChristoffelContraction (I := I) g p
          (q r) (q r) (u r)) z).symm
    have hgramZ :
        (S.metric (T - r ^ 2)).inner ((extChartAt I p).symm (u r))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r)) (q r))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r))
              (chartChristoffelContraction (I := I) g p (q r) z (u r))) =
          inner Real (Family.Gram.chartGramOp (I := I) (S.family D) p
            (T - r ^ 2, u r) (q r))
            (chartChristoffelContraction (I := I) g p (q r) z (u r)) := by
      exact (Family.Gram.chartGramOp_inner (I := I) (S.family D) p (T - r ^ 2, u r) (q r)
        (chartChristoffelContraction (I := I) g p (q r) z (u r))).symm
    dsimp only [g] at hgramA hgramZ
    dsimp only [g]
    congr 1
    congr 1

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lGramPair_shift
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T a : Real) (p : M) (u q : Real → E) (r : Real) (q' z : E)
    (ht : T - (a + r) ^ 2 ∈ D.regular)
    (hy : u r ∈ interior (extChartAt I p).target)
    (hu : HasDerivAt u (q r) r) (hq : HasDerivAt q q' r) :
    HasDerivAt
      (fun x => inner Real
        (Family.Gram.chartGramOp (I := I) (S.family D) p
          (T - (a + x) ^ 2, u x) (q x)) z)
      (inner Real
          (Family.Gram.chartGramOp (I := I) (S.family D) p
            (T - (a + r) ^ 2, u r)
            (q' + chartChristoffelContraction (I := I)
              (S.metric (T - (a + r) ^ 2)) p
              (q r) (q r) (u r))) z +
        inner Real
          (Family.Gram.chartGramOp (I := I) (S.family D) p
            (T - (a + r) ^ 2, u r) (q r))
          (chartChristoffelContraction (I := I)
            (S.metric (T - (a + r) ^ 2)) p
            (q r) z (u r)) +
        4 * (a + r) * S.ricciAt (T - (a + r) ^ 2)
          ((extChartAt I p).symm (u r))
          (vec2 (trivFromE (I := I) p ((extChartAt I p).symm (u r)) (q r))
            (trivFromE (I := I) p ((extChartAt I p).symm (u r)) z))) r := by
  let U : Real → E := fun s => u (s - a)
  let Q : Real → E := fun s => q (s - a)
  have hshift : HasDerivAt (fun s : Real => s - a) 1 (a + r) := by
    simpa using (hasDerivAt_id (x := a + r)).sub_const a
  have har : a + r - a = r := by ring
  have hu' : HasDerivAt u (q r) (a + r - a) := by simpa only [har] using hu
  have hq' : HasDerivAt q q' (a + r - a) := by simpa only [har] using hq
  have hU : HasDerivAt U (Q (a + r)) (a + r) := by
    dsimp only [U, Q]
    rw [har]
    have h := hu'.scomp (a + r) hshift
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hQ : HasDerivAt Q q' (a + r) := by
    dsimp only [Q]
    have h := hq'.scomp (a + r) hshift
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have habs := lGramPair_deriv (I := I) S hS T p U Q (a + r) q' z
    (by simpa only [U, Q, add_sub_cancel_left] using ht)
    (by simpa only [U, Q, add_sub_cancel_left] using hy) hU hQ
  have hplus : HasDerivAt (fun x : Real => a + x) 1 r := by
    exact (hasDerivAt_id (𝕜 := Real) (x := r)).const_add a
  dsimp only [U, Q] at habs
  simp only [har] at habs
  have hcomp := habs.comp r hplus
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · change inner Real
        (Family.Gram.chartGramOp (I := I) (S.family D) p (T - (a + x) ^ 2, u x) (q x)) z =
      inner Real
        (Family.Gram.chartGramOp (I := I) (S.family D) p
          (T - (a + x) ^ 2, u (a + x - a)) (q (a + x - a))) z
    have hax : a + x - a = x := by ring
    rw [hax]
  · rw [har, mul_one]
    rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem lPosRep_apply
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (q : Real → E) (r : Real) (w : E) :
    lChartPositionDerivativeRepresentative (I := I) S D T a p u q r w =
      (1 / 2 : Real) *
          inner Real
            (((fderiv Real (Family.Gram.chartGramOp (I := I) (S.family D) p)
              (T - (a + r) ^ 2, u.toFun r)) (0, w)) (q r)) (q r) +
        2 * (a + r) ^ 2 *
          chartScalCov (I := I) S p
            (T - (a + r) ^ 2, u.toFun r) w := by
  classical
  have hcoord (i : Fin (Module.finrank Real E)) :
      chartCoordCLM E i w = (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w i := rfl
  have hkin :
      (∑ i : Fin (Module.finrank Real E),
        inner Real
            (((1 / 2 : Real) •
              (fderiv Real (Family.Gram.chartGramOp (I := I) (S.family D) p)
                (T - (a + r) ^ 2, u.toFun r))
                (0, DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i)) (q r)) (q r) *
          chartCoordCLM E i w) =
        (1 / 2 : Real) *
          inner Real
            (((fderiv Real (Family.Gram.chartGramOp (I := I) (S.family D) p)
              (T - (a + r) ^ 2, u.toFun r)) (0, w)) (q r)) (q r) := by
    simp_rw [hcoord]
    conv_rhs => rw [← (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr w]
    simp only [smul_apply, real_inner_smul_left]
    change (∑ i : Fin (Module.finrank Real E),
        (1 / 2 : Real) *
          inner Real
            ((((fderiv Real (Family.Gram.chartGramOp (I := I) (S.family D) p)
              (T - (a + r) ^ 2, u.toFun r)).comp
                (ContinuousLinearMap.inr Real Real E))
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i)) (q r)) (q r) *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w i) =
      (1 / 2 : Real) * inner Real
        ((((fderiv Real (Family.Gram.chartGramOp (I := I) (S.family D) p)
          (T - (a + r) ^ 2, u.toFun r)).comp
            (ContinuousLinearMap.inr Real Real E))
          (∑ i, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w i) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i))
          (q r)) (q r)
    rw [map_sum, sum_apply, sum_inner]
    simp only [map_smul, smul_apply,
      real_inner_smul_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.inr_apply]
    ring
  have hscal :
      (∑ i : Fin (Module.finrank Real E),
        2 * (a + r) ^ 2 *
            chartScalCov (I := I) S p
              (T - (a + r) ^ 2, u.toFun r) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i) *
          chartCoordCLM E i w) =
        2 * (a + r) ^ 2 *
          chartScalCov (I := I) S p
            (T - (a + r) ^ 2, u.toFun r) w := by
    simp_rw [hcoord]
    conv_rhs => rw [← (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr w]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [lChartPositionDerivativeRepresentative]
  simp only [sum_apply, smul_apply,
    smul_eq_mul]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  exact congrArg₂ (fun x y : Real => x + y) hkin hscal

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
private theorem lForcePair
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T a : Real) (p : M) {L : Real} (u : timeH1 E L)
    (q : Real → E) (r : Real)
    (ht : T - (a + r) ^ 2 ∈ D.regular)
    (hy : u.toFun r ∈ interior (extChartAt I p).target) (w : E) :
    inner Real (lChartForceRepresentative (I := I) S D T a p u q r) w =
      inner Real
          (Family.Gram.chartGramOp (I := I) (S.family D) p
            (T - (a + r) ^ 2, u.toFun r) (q r))
          (chartChristoffelContraction (I := I)
            (S.metric (T - (a + r) ^ 2)) p
            (q r) w (u.toFun r)) +
        2 * (a + r) ^ 2 *
          chartScalCov (I := I) S p
            (T - (a + r) ^ 2, u.toFun r) w := by
  rw [lChartForceRepresentative, ContinuousLinearMap.adjoint_inner_left]
  have hone (x : Real) : inner Real 1 x = x := by
    rw [real_inner_eq_re_inner, RCLike.inner_apply]
    simp
  rw [hone, lPosRep_apply]
  rw [Family.Gram.chartGram_spatial (I := I) hS.smoothMetric p ht hy (q r) w]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
private theorem lScalPair
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (p : M) {t : Real} {y : E} (ht : t ∈ D.regular)
    (hy : y ∈ interior (extChartAt I p).target) (w : E) :
    chartScalCov (I := I) S p (t, y) w =
      let x := (extChartAt I p).symm y
      (S.metric t).inner x
        (gradientFun (I := I) (S.metric t) (S.scalar t) x)
        (trivFromE (I := I) p x w) := by
  let x : M := (extChartAt I p).symm y
  let Y : TangentSpace I x := trivFromE (I := I) p x w
  have hyt : y ∈ (extChartAt I p).target := interior_subset hy
  have hxsrc : x ∈ (chartAt H p).source := by
    have hxext : x ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target hyt
    simpa only [extChartAt_source] using hxext
  have hright : extChartAt I p x = y := (extChartAt I p).right_inv hyt
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hxsrc
  have hf : MDifferentiableAt I 𝓘(Real, Real) (S.scalar t) x :=
    (scalarSmoothOfSolution (I := I) S t).mdifferentiableAt (by simp)
  rw [chartScalCov_apply (I := I) S hS p ht hy]
  change _ = (S.metric t).inner x
    (gradientFun (I := I) (S.metric t) (S.scalar t) x) Y
  rw [inner_gradientFun]
  have hmf := mfderiv_scalar_eq_chart_fderiv (I := I) p
    (S.scalar t) hxsrc (by simpa only [hright] using hy) hf Y
  rw [(trivializationAt E (TangentSpace (I)) (p)).continuousLinearMapAt_symmL (R := ℝ) hxbase w, hright] at hmf
  exact hmf.symm

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
private theorem lAccelPair
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T s : Real) (p : M) {y : E}
    (ht : T - s ^ 2 ∈ D.regular)
    (hy : y ∈ interior (extChartAt I p).target) (q w : E) :
    let x := (extChartAt I p).symm y
    let A := trivFromE (I := I) p x q
    let Y := trivFromE (I := I) p x w
    inner Real
        (Family.Gram.chartGramOp (I := I) (S.family D) p (T - s ^ 2, y)
          (trivToE (I := I) p x (lRegularizedAccel S T s x A))) w =
      2 * s ^ 2 * chartScalCov (I := I) S p (T - s ^ 2, y) w -
        4 * s * S.ricciAt (T - s ^ 2) x (vec2 A Y) := by
  let x : M := (extChartAt I p).symm y
  let A : TangentSpace I x := trivFromE (I := I) p x q
  let Y : TangentSpace I x := trivFromE (I := I) p x w
  have hyt : y ∈ (extChartAt I p).target := interior_subset hy
  have hxsrc : x ∈ (chartAt H p).source := by
    have hxext : x ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target hyt
    simpa only [extChartAt_source] using hxext
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hxsrc
  have hright : (extChartAt I p).symm y = x := rfl
  dsimp only
  rw [Family.Gram.chartGramOp_inner]
  change (S.metric (T - s ^ 2)).inner x
      (trivFromE (I := I) p x
        (trivToE (I := I) p x (lRegularizedAccel S T s x A))) Y = _
  rw [(trivializationAt E (TangentSpace (I)) (p)).symmL_continuousLinearMapAt (R := ℝ) hxbase]
  rw [(S.metric (T - s ^ 2)).symm x]
  rw [lRegularizedAccel_inner]
  rw [← lScalPair (I := I) S hS p ht hy w]
  have hric : S.ricciAt (T - s ^ 2) x (vec2 Y A) =
      S.ricciAt (T - s ^ 2) x (vec2 A Y) := by
    change metricRicciAt (I := I) (S.metric (T - s ^ 2)) x (vec2 Y A) =
      metricRicciAt (I := I) (S.metric (T - s ^ 2)) x (vec2 A Y)
    rw [metricRicciAt_apply_eq_ricciTensor,
      metricRicciAt_apply_eq_ricciTensor, ricciTensor_symm]
  rw [hric]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lChart_momentum_deriv_eq_force_iff_velocity_deriv_eq_lPhaseField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T a : Real) (p : M) {L : Real} (u : timeH1 E L)
    (q : Real → E) (r : Real)
    (ht : T - (a + r) ^ 2 ∈ D.regular)
    (hy : u.toFun r ∈ interior (extChartAt I p).target)
    (hu : HasDerivAt u.toFun (q r) r)
    (hq : DifferentiableAt Real q r) :
    deriv (fun z => Family.Gram.chartGramOp (I := I) (S.family D) p
      (T - (a + z) ^ 2, u.toFun z) (q z)) r =
        lChartForceRepresentative (I := I) S D T a p u q r ↔
      deriv q r =
        (lPhaseField S T p (a + r) (u.toFun r, q r)).2 := by
  let Gfam : Real → E → E →L[Real] E := fun z y =>
    Family.Gram.chartGramOp (I := I) (S.family D) p (T - (a + z) ^ 2, y)
  let F : Real → E × E → E := fun z w =>
    lChartForceRepresentative (I := I) S D T a p u (fun _ => w.2) z
  let mom : Real → E := fun z => Family.Gram.chartGramOp (I := I) (S.family D) p
    (T - (a + z) ^ 2, u.toFun z) (q z)
  let G : E →L[Real] E := Family.Gram.chartGramOp (I := I) (S.family D) p
    (T - (a + r) ^ 2, u.toFun r)
  let christ : E := chartChristoffelContraction (I := I)
    (S.metric (T - (a + r) ^ 2)) p (q r) (q r) (u.toFun r)
  let x : M := (extChartAt I p).symm (u.toFun r)
  let A : TangentSpace I x := trivFromE (I := I) p x (q r)
  let accel : E := trivToE (I := I) p x
    (lRegularizedAccel S T (a + r) x A)
  have harg : DifferentiableAt Real
      (fun z : Real => (T - (a + z) ^ 2, u.toFun z)) r := by
    exact (((differentiableAt_const (c := T)).sub
      (((differentiableAt_const (c := a)).add differentiableAt_id).pow 2)).prodMk
        hu.differentiableAt)
  have hGram : DifferentiableAt Real
      (Family.Gram.chartGramOp (I := I) (S.family D) p)
      (T - (a + r) ^ 2, u.toFun r) := by
    have hs := Family.Gram.chartGramOp_smooth (I := I) hS.smoothMetric p
      (K := interior (extChartAt I p).target) Subset.rfl
    exact (hs.contDiffAt
      ((D.regular_isOpen.prod isOpen_interior).mem_nhds ⟨ht, hy⟩)).differentiableAt
        (by simp)
  let Afun : Real → E →L[Real] E := fun z =>
    Family.Gram.chartGramOp (I := I) (S.family D) p (T - (a + z) ^ 2, u.toFun z)
  have hA : DifferentiableAt Real Afun r := by
    exact DifferentiableAt.comp (x := r)
      (f := fun z : Real => (T - (a + z) ^ 2, u.toFun z))
      (g := fun w : Real × E => Family.Gram.chartGramOp (I := I) (S.family D) p w) hGram harg
  let d : E := deriv (fun z => Afun z (q r)) r
  have hd : d = deriv Afun r (q r) := by
    dsimp only [d]
    rw [deriv_clm_apply hA (differentiableAt_const (c := q r))]
    simp
  have hmom : DifferentiableAt Real mom r := by
    exact (hGram.comp r harg).clm_apply hq
  have hpair (z : E) :
      inner Real (deriv mom r) z =
        inner Real (G (deriv q r + christ)) z +
          inner Real (G (q r))
            (chartChristoffelContraction (I := I)
              (S.metric (T - (a + r) ^ 2)) p
              (q r) z (u.toFun r)) +
          4 * (a + r) * S.ricciAt (T - (a + r) ^ 2) x
            (vec2 A (trivFromE (I := I) p x z)) := by
    have hinner : HasDerivAt (fun s => inner Real (mom s) z)
        (inner Real (deriv mom r) z) r := by
      simpa only [inner_zero_right, zero_add] using
        hmom.hasDerivAt.inner Real (hasDerivAt_const r z)
    have hmove := lGramPair_shift (I := I) S hS T a p u.toFun q r
      (deriv q r) z ht hy hu hq.hasDerivAt
    exact hinner.unique hmove
  have hmomA : deriv mom r = d + G (deriv q r) := by
    change deriv (fun z => Afun z (q z)) r = d + Afun r (deriv q r)
    rw [deriv_clm_apply hA hq, hd]
  have hd_pair (z : E) :
      inner Real d z =
        inner Real (G christ) z +
          inner Real (G (q r))
            (chartChristoffelContraction (I := I)
              (S.metric (T - (a + r) ^ 2)) p
              (q r) z (u.toFun r)) +
          4 * (a + r) * S.ricciAt (T - (a + r) ^ 2) x
            (vec2 A (trivFromE (I := I) p x z)) := by
    have hp := hpair z
    rw [hmomA] at hp
    simp only [map_add, inner_add_left] at hp
    linarith
  have hunit : IsUnit G := by
    exact Family.Gram.chartGramOp_unit (I := I) hS.smoothMetric
      (J := {T - (a + r) ^ 2})
      (by simpa only [singleton_subset_iff] using ht) p
      (K := {u.toFun r})
      (by simpa only [singleton_subset_iff] using hy)
      (T - (a + r) ^ 2, u.toFun r) (by simp)
  have hinj : Function.Injective G :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
  have hgen := DifferentialGeometry.Geometry.Geodesic.momentum_deriv_eq_force_iff_velocity_deriv_eq_phaseField
    (E := E) Gfam F u.toFun q r
    (ContinuousLinearMap.isUnit_iff_bijective.mp hunit) hA hq
  have hFforce : F r (u.toFun r, q r) =
      lChartForceRepresentative (I := I) S D T a p u q r := rfl
  have hPhase (z : E) :
      inner Real (G (-christ + accel)) z =
        inner Real (F r (u.toFun r, q r)) z - inner Real d z := by
    have hf := lForcePair (I := I) S hS T a p u q r ht hy z
    have hdp := hd_pair z
    have ha := lAccelPair (I := I) S hS T (a + r) p ht hy (q r) z
    change inner Real (G accel) z =
      2 * (a + r) ^ 2 *
          chartScalCov (I := I) S p
            (T - (a + r) ^ 2, u.toFun r) z -
        4 * (a + r) * S.ricciAt (T - (a + r) ^ 2) x
          (vec2 A (trivFromE (I := I) p x z)) at ha
    have hlin : inner Real (G (-christ + accel)) z =
        inner Real (G accel) z - inner Real (G christ) z := by
      rw [map_add, map_neg, inner_add_left, inner_neg_left]
      abel
    rw [hFforce, hlin, hf, hdp, ha]
    linarith
  have hphaseG : G (lPhaseField S T p (a + r) (u.toFun r, q r)).2 =
      F r (u.toFun r, q r) - d := by
    apply ext_inner_right Real
    intro z
    have h := hPhase z
    simpa only [lPhaseField, christ, accel, x, A, inner_sub_left] using h
  have hGinv : G (DifferentialGeometry.Geometry.Geodesic.phaseField Gfam F u.toFun q r) =
      F r (u.toFun r, q r) - d := by
    let U : E →L[Real] E := ↑hunit.unit
    let V : E →L[Real] E := ↑(hunit.unit)⁻¹
    have hUA : U = G := hunit.unit_spec
    have hVU (y : E) : U (V y) = y := by
      dsimp only [U, V]
      rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    have hinv : Ring.inverse G = V := by
      rw [show G = ↑hunit.unit from hunit.unit_spec.symm]
      exact Ring.inverse_unit hunit.unit
    change G ((Ring.inverse G) (F r (u.toFun r, q r) - d)) =
      F r (u.toFun r, q r) - d
    rw [hinv]
    exact hVU _
  have hphaseField : DifferentialGeometry.Geometry.Geodesic.phaseField Gfam F u.toFun q r =
      (lPhaseField S T p (a + r) (u.toFun r, q r)).2 :=
    hinj (hGinv.trans hphaseG.symm)
  rw [hFforce, hphaseField] at hgen
  simpa only [Gfam, mom] using hgen

end DifferentialGeometry.RicciFlow.Perelman

end
