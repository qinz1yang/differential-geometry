module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Family



open _root_.Bundle Filter Set
open scoped Manifold ContDiff _root_.Topology

open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Operator

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}
variable {g : Real → SmoothRiemannianMetric I M}
variable {tau0 : Real}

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
omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [T2Space M] [SigmaCompactSpace M] in
theorem MetricFamilySmoothOn.hasDerivAt_inner_along_curve_of_chart
    (hg : MetricFamilySmoothOn D g)
    {φ : Real → Real} {c : Real} (hφ : HasDerivAt φ c tau0)
    (ht : φ tau0 ∈ D.regular)
    (gamma : Real → M)
    (V W : ∀ tau, TangentSpace I (gamma tau))
    (hgamma_cont : ContinuousAt gamma tau0)
    (hgamma_chart :
      DifferentiableAt Real (AlongCurve.chartCurve (I := I) (gamma tau0) gamma) tau0)
    (hV : DifferentiableAt Real (chartRepAt (I := I) gamma V tau0) tau0)
    (hW : DifferentiableAt Real (chartRepAt (I := I) gamma W tau0) tau0)
    (hmetric : DifferentiableAt Real
      (fun u : Real => (g u).inner (gamma tau0) (V tau0) (W tau0)) (φ tau0)) :
    HasDerivAt
      (fun tau : Real =>
        (g (φ tau)).inner (gamma tau) (V tau) (W tau))
      ((g (φ tau0)).inner (gamma tau0)
          (covDerivAlong (I := I) (g (φ tau0)) gamma V tau0)
          (W tau0) +
        (g (φ tau0)).inner (gamma tau0) (V tau0)
          (covDerivAlong (I := I) (g (φ tau0)) gamma W tau0) +
        deriv (fun u : Real => (g u).inner (gamma tau0) (V tau0) (W tau0))
          (φ tau0) * c)
      tau0 := by
  classical
  set alpha : M := gamma tau0 with halpha
  set e := trivializationAt E (TangentSpace I : M → Type _) alpha with he
  set b := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E with hb
  set u : Real → E := AlongCurve.chartCurve (I := I) alpha gamma with hu
  set Vrep : Real → E := chartRepAt (I := I) gamma V tau0 with hVrep
  set Wrep : Real → E := chartRepAt (I := I) gamma W tau0 with hWrep
  set Q : Real × Real → Real := fun p =>
    ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
      Coordinates.chartGramOnE (I := I) (g (φ p.1)) alpha i j (u p.2) *
        chartCoord (E := E) i (Vrep p.2) * chartCoord (E := E) j (Wrep p.2)
    with hQ
  have hu0 : u tau0 ∈ (extChartAt I alpha).target := by
    have hxsrc : gamma tau0 ∈ (extChartAt I alpha).source := by
      rw [extChartAt_source, halpha]
      exact mem_chart_source H (gamma tau0)
    exact (extChartAt I alpha).map_source hxsrc
  have hinv0 : (extChartAt I alpha).symm (u tau0) = alpha := by
    calc
      (extChartAt I alpha).symm (u tau0) = gamma tau0 := by
        rw [hu, chartCurve_def]
        exact (extChartAt I alpha).left_inv (by
          rw [extChartAt_source, halpha]
          exact mem_chart_source H (gamma tau0))
      _ = alpha := halpha.symm
  have hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) (e.localFrame b) e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet I (∞ : WithTop ℕ∞) b
  have hentry : ∀ i j : Fin (Module.finrank Real E),
      DifferentiableAt Real
        (fun q : Real × E =>
          Coordinates.chartGramOnE (I := I) (g q.1) alpha i j q.2)
        (φ tau0, u tau0) := by
    intro i j
    have hcompOn := hg.frameCompSmooth (e.localFrame b) hframe i j
    have hbase : alpha ∈ e.baseSet := by simp [e]
    have hcompBase : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real)
        (∞ : WithTop ℕ∞)
        (fun q : Real × M =>
          (g q.1).inner q.2
            (e.localFrame b i q.2) (e.localFrame b j q.2))
        (φ tau0, alpha) :=
      hcompOn.contMDiffAt
        (prod_mem_nhds (D.regular_isOpen.mem_nhds ht)
          (e.open_baseSet.mem_nhds hbase))
    have hcompDiff : MDifferentiableAt (𝓘(Real, Real).prod I) 𝓘(Real, Real)
        (fun q : Real × M =>
          (g q.1).inner q.2
            (e.localFrame b i q.2) (e.localFrame b j q.2))
        (φ tau0, alpha) :=
      hcompBase.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hsymm : ContMDiffAt 𝓘(Real, E) I (∞ : WithTop ℕ∞)
        (extChartAt I alpha).symm (u tau0) :=
      (contMDiffOn_extChartAt_symm (I := I) (n := (∞ : WithTop ℕ∞)) alpha).contMDiffAt
        ((isOpen_extChartAt_target (I := I) alpha).mem_nhds hu0)
    have hsymmDiff : MDifferentiableAt (𝓘(Real, Real).prod 𝓘(Real, E)) I
        (fun q : Real × E => (extChartAt I alpha).symm q.2)
        (φ tau0, u tau0) :=
      (hsymm.comp (φ tau0, u tau0) contMDiffAt_snd).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have harg : MDifferentiableAt (𝓘(Real, Real).prod 𝓘(Real, E))
        (𝓘(Real, Real).prod I)
        (fun q : Real × E => (q.1, (extChartAt I alpha).symm q.2))
        (φ tau0, u tau0) :=
      (contMDiffAt_fst (n := (∞ : WithTop ℕ∞))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) |>.prodMk hsymmDiff
    have hcompDiff' : MDifferentiableAt (𝓘(Real, Real).prod I) 𝓘(Real, Real)
        (fun q : Real × M =>
          (g q.1).inner q.2
            (e.localFrame b i q.2) (e.localFrame b j q.2))
        (φ tau0, (extChartAt I alpha).symm (u tau0)) := by
      simpa only [hinv0] using hcompDiff
    have hjoint : MDifferentiableAt (𝓘(Real, Real).prod 𝓘(Real, E)) 𝓘(Real, Real)
        (fun q : Real × E =>
          (g q.1).inner ((extChartAt I alpha).symm q.2)
            (e.localFrame b i ((extChartAt I alpha).symm q.2))
            (e.localFrame b j ((extChartAt I alpha).symm q.2)))
        (φ tau0, u tau0) := by
      change MDifferentiableAt (𝓘(Real, Real).prod 𝓘(Real, E)) 𝓘(Real, Real)
        ((fun q : Real × M =>
          (g q.1).inner q.2
            (e.localFrame b i q.2) (e.localFrame b j q.2)) ∘
          fun q : Real × E => (q.1, (extChartAt I alpha).symm q.2))
        (φ tau0, u tau0)
      exact hcompDiff'.comp (φ tau0, u tau0) harg
    have htarget : ∀ᶠ q : Real × E in nhds (φ tau0, u tau0),
        q.2 ∈ (extChartAt I alpha).target :=
      (continuous_snd.tendsto (φ tau0, u tau0)).eventually
        ((isOpen_extChartAt_target (I := I) alpha).mem_nhds hu0)
    have heq :
        (fun q : Real × E =>
          (g q.1).inner ((extChartAt I alpha).symm q.2)
            (e.localFrame b i ((extChartAt I alpha).symm q.2))
            (e.localFrame b j ((extChartAt I alpha).symm q.2))) =ᶠ[nhds (φ tau0, u tau0)]
        (fun q : Real × E =>
          Coordinates.chartGramOnE (I := I) (g q.1) alpha i j q.2) := by
      filter_upwards [htarget] with q hq
      have hxsrc : (extChartAt I alpha).symm q.2 ∈ (extChartAt I alpha).source :=
        (extChartAt I alpha).map_target hq
      have hxbase : (extChartAt I alpha).symm q.2 ∈ e.baseSet := by
        rw [he, TangentBundle.trivializationAt_baseSet]
        rw [← extChartAt_source_eq_chartAt_source (I := I)]
        exact hxsrc
      rw [Coordinates.chartGramOnE_def, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply,
        e.localFrame_apply_of_mem_baseSet b hxbase,
        e.localFrame_apply_of_mem_baseSet b hxbase]
      simp only [e, b, Bundle.Trivialization.basisAt, Module.Basis.map_apply,
        Trivialization.linearEquivAt_symm_apply, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber,
        Trivialization.symmL_apply _ hxbase]
    rw [← mdifferentiableAt_iff_differentiableAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hjoint.congr_of_eventuallyEq heq.symm
  have hpair : DifferentiableAt Real
      (fun p : Real × Real => (φ p.1, u p.2)) (tau0, tau0) := by
    have htpart : DifferentiableAt Real (fun p : Real × Real => φ p.1)
        (tau0, tau0) :=
      hφ.differentiableAt.comp (tau0, tau0) differentiableAt_fst
    have hsnd : DifferentiableAt Real (fun p : Real × Real => p.2)
        (tau0, tau0) := differentiableAt_snd
    have hup : DifferentiableAt Real (fun p : Real × Real => u p.2)
        (tau0, tau0) := by
      change DifferentiableAt Real (u ∘ fun p : Real × Real => p.2) (tau0, tau0)
      exact hgamma_chart.comp (tau0, tau0) hsnd
    exact htpart.prodMk hup
  have hVpair : DifferentiableAt Real (fun p : Real × Real => Vrep p.2)
      (tau0, tau0) := by
    have hsnd : DifferentiableAt Real (fun p : Real × Real => p.2)
        (tau0, tau0) := differentiableAt_snd
    change DifferentiableAt Real (Vrep ∘ fun p : Real × Real => p.2) (tau0, tau0)
    exact hV.comp (tau0, tau0) hsnd
  have hWpair : DifferentiableAt Real (fun p : Real × Real => Wrep p.2)
      (tau0, tau0) := by
    have hsnd : DifferentiableAt Real (fun p : Real × Real => p.2)
        (tau0, tau0) := differentiableAt_snd
    change DifferentiableAt Real (Wrep ∘ fun p : Real × Real => p.2) (tau0, tau0)
    exact hW.comp (tau0, tau0) hsnd
  have hQdiff : DifferentiableAt Real Q (tau0, tau0) := by
    rw [hQ]
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
    have hG := (hentry i j).comp (tau0, tau0) hpair
    have hVi := (chartCoordCLM (E := E) i).differentiableAt.comp
      (tau0, tau0) hVpair
    have hWj := (chartCoordCLM (E := E) j).differentiableAt.comp
      (tau0, tau0) hWpair
    change DifferentiableAt Real
      ((((fun q : Real × E =>
        Coordinates.chartGramOnE (I := I) (g q.1) alpha i j q.2) ∘
          fun p : Real × Real => (φ p.1, u p.2)) *
        ((chartCoordCLM (E := E) i) ∘ fun p : Real × Real => Vrep p.2)) *
        ((chartCoordCLM (E := E) j) ∘ fun p : Real × Real => Wrep p.2))
      (tau0, tau0)
    exact (hG.mul hVi).mul hWj
  have hbase_nhds : {s : Real | gamma s ∈ e.baseSet} ∈ nhds tau0 := by
    have hbase : gamma tau0 ∈ e.baseSet := by simp [halpha, e]
    exact hgamma_cont (e.open_baseSet.mem_nhds hbase)
  have hdiagEq :
      (fun s : Real =>
        (g (φ s)).inner (gamma s) (V s) (W s)) =ᶠ[nhds tau0]
        (fun s : Real => Q (s, s)) := by
    filter_upwards [hbase_nhds] with s hs
    have hVr : e.symmL Real (gamma s) (Vrep s) = V s := by
      simpa [hVrep, chartRepAt_apply] using
        e.symmL_continuousLinearMapAt (R := Real) hs (V s)
    have hWr : e.symmL Real (gamma s) (Wrep s) = W s := by
      simpa [hWrep, chartRepAt_apply] using
        e.symmL_continuousLinearMapAt (R := Real) hs (W s)
    rw [hQ]
    have hinv : (extChartAt I alpha).symm (u s) = gamma s := by
      rw [hu, chartCurve_def]
      exact (extChartAt I alpha).left_inv (by
        rw [extChartAt_source_eq_chartAt_source (I := I)]
        simpa [e, TangentBundle.trivializationAt_baseSet] using hs)
    rw [← hVr, ← hWr,
      inner_eq_chartGramOnE_bilinear_on_baseSet (I := I)
        (g (φ s)) alpha (Vrep s) (Wrep s)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Coordinates.chartGramOnE_def, hinv]
  have hspace :=
    DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.metric_compat_hasDerivAt_inner_of_chartCurveDeriv
      (I := I) (g (φ tau0)) gamma V W tau0
      hgamma_cont hgamma_chart hV hW
  have hspaceQ : HasDerivAt (fun s : Real => Q (tau0, s))
      ((g (φ tau0)).inner (gamma tau0)
          (covDerivAlong (I := I) (g (φ tau0)) gamma V tau0)
          (W tau0) +
        (g (φ tau0)).inner (gamma tau0) (V tau0)
          (covDerivAlong (I := I) (g (φ tau0)) gamma W tau0)) tau0 := by
    apply hspace.congr_of_eventuallyEq
    filter_upwards [hbase_nhds] with s hs
    have hVr : e.symmL Real (gamma s) (Vrep s) = V s := by
      simpa [hVrep, chartRepAt_apply] using
        e.symmL_continuousLinearMapAt (R := Real) hs (V s)
    have hWr : e.symmL Real (gamma s) (Wrep s) = W s := by
      simpa [hWrep, chartRepAt_apply] using
        e.symmL_continuousLinearMapAt (R := Real) hs (W s)
    rw [hQ]
    have hinv : (extChartAt I alpha).symm (u s) = gamma s := by
      rw [hu, chartCurve_def]
      exact (extChartAt I alpha).left_inv (by
        rw [extChartAt_source_eq_chartAt_source (I := I)]
        simpa [e, TangentBundle.trivializationAt_baseSet] using hs)
    rw [← hVr, ← hWr,
      inner_eq_chartGramOnE_bilinear_on_baseSet (I := I)
        (g (φ tau0)) alpha (Vrep s) (Wrep s)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Coordinates.chartGramOnE_def, hinv]
  have hmetricDeriv : HasDerivAt
      (fun u : Real => (g u).inner (gamma tau0) (V tau0) (W tau0))
      (deriv (fun u : Real => (g u).inner (gamma tau0) (V tau0) (W tau0))
        (φ tau0)) (φ tau0) :=
    hmetric.hasDerivAt
  have htime := hmetricDeriv.comp tau0 hφ
  have htimeQ : HasDerivAt (fun s : Real => Q (s, tau0))
      (deriv (fun u : Real => (g u).inner (gamma tau0) (V tau0) (W tau0))
        (φ tau0) * c) tau0 := by
    apply htime.congr_of_eventuallyEq
    rw [hQ]
    have hbase : gamma tau0 ∈ e.baseSet := by simp [halpha, e]
    have hVr : e.symmL Real (gamma tau0) (Vrep tau0) = V tau0 := by
      simpa [hVrep, chartRepAt_apply] using
        e.symmL_continuousLinearMapAt (R := Real) hbase (V tau0)
    have hWr : e.symmL Real (gamma tau0) (Wrep tau0) = W tau0 := by
      simpa [hWrep, chartRepAt_apply] using
        e.symmL_continuousLinearMapAt (R := Real) hbase (W tau0)
    filter_upwards [] with s
    have hinv : (extChartAt I alpha).symm (u tau0) = gamma tau0 := by
      rw [hu, chartCurve_def]
      exact (extChartAt I alpha).left_inv (by
        rw [extChartAt_source_eq_chartAt_source (I := I)]
        exact mem_chart_source H (gamma tau0))
    change (∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
      Coordinates.chartGramOnE (I := I) (g (φ s)) alpha i j (u tau0) *
        chartCoord (E := E) i (Vrep tau0) * chartCoord (E := E) j (Wrep tau0)) =
      (g (φ s)).inner (gamma tau0) (V tau0) (W tau0)
    rw [← hVr, ← hWr,
      inner_eq_chartGramOnE_bilinear_on_baseSet (I := I)
        (g (φ s)) alpha (Vrep tau0) (Wrep tau0)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Coordinates.chartGramOnE_def, hinv]
  have hQdiag := hasDerivAt_diag Q tau0 hQdiff htimeQ hspaceQ
  exact (hQdiag.congr_of_eventuallyEq hdiagEq).congr_deriv (by ring)


omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [T2Space M] [SigmaCompactSpace M] in
theorem MetricFamilySmoothOn.hasDerivAt_inner_along_curve
    {D : Analysis.TimeInterval.RealTimeInterval} {g : Real → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g)
    {φ : Real → Real} {c : Real} (hφ : HasDerivAt φ c tau0)
    (ht : φ tau0 ∈ D.regular)
    {gamma : Real → M}
    {V W : ∀ tau, TangentSpace I (gamma tau)}
    (hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma tau0)
    (hV : DifferentiableAt Real (chartRepAt (I := I) gamma V tau0) tau0)
    (hW : DifferentiableAt Real (chartRepAt (I := I) gamma W tau0) tau0)
    (hmetric : DifferentiableAt Real
      (fun u : Real => (g u).inner (gamma tau0) (V tau0) (W tau0)) (φ tau0)) :
    HasDerivAt
      (fun tau : Real =>
        (g (φ tau)).inner (gamma tau) (V tau) (W tau))
      ((g (φ tau0)).inner (gamma tau0)
          (covDerivAlong (I := I) (g (φ tau0)) gamma V tau0)
          (W tau0) +
        (g (φ tau0)).inner (gamma tau0) (V tau0)
          (covDerivAlong (I := I) (g (φ tau0)) gamma W tau0) +
        deriv (fun u : Real => (g u).inner (gamma tau0) (V tau0) (W tau0))
          (φ tau0) * c)
      tau0 := by
  have hgamma_cont : ContinuousAt gamma tau0 := hgamma.continuousAt
  have hgamma_chart : DifferentiableAt Real
      (AlongCurve.chartCurve (I := I) (gamma tau0) gamma) tau0 := by
    exact ((mdifferentiableAt_extChartAt
      (I := I) (x := gamma tau0) (mem_chart_source H (gamma tau0))).comp
        tau0 hgamma).differentiableAt
  exact MetricFamilySmoothOn.hasDerivAt_inner_along_curve_of_chart hg hφ ht gamma V W
    hgamma_cont hgamma_chart hV hW hmetric



end DifferentialGeometry.Geometry.Metric.Family

end
