module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.C1Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.EulerLagrangeRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.Extension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Length
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CompactSublevel

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Set Filter MeasureTheory
open scoped ContDiff _root_.Manifold


universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
theorem lCost_eq_regularity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (x y : M) (tau : Real) (htau : 0 ≤ tau) :
    lCost S T x y tau =
      lRegularizedCostC1 S T 0 (Real.sqrt tau) x y := by
  unfold lCost lRegularizedCostC1
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨alpha, halpha, h0, ht, hr⟩
    refine ⟨alpha, halpha, h0, ht, ?_⟩
    rw [lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T alpha tau htau] at hr
    exact hr
  · rintro ⟨alpha, halpha, h0, ht, hr⟩
    refine ⟨alpha, halpha, h0, ht, ?_⟩
    rw [lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T alpha tau htau]
    exact hr

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong in
theorem exists_lRegularizedMinOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T t0 t1 b : Real) (hb : 0 < b)
    (htime : Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ Icc t0 t1)
    (x y : M) (alpha0 : Real → M)
    (halpha0 : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha0)
    (h00 : alpha0 0 = x) (h0b : alpha0 b = y)
    (hreg : ∀ s ∈ Icc (0 : Real) b, T - s ^ 2 ∈ D.regular) :
    ∃ (alpha : Real → M) (Z : TangentSpace I x),
      IsLRegularizedCurveOn S D T alpha (Icc (0 : Real) b) x Z ∧
        b ∈ lRegularizedDomain S D T x Z ∧
          Set.EqOn (lRegularizedCurve S D T x Z) alpha (Icc (0 : Real) b) ∧
            alpha b = y ∧
            lRegularizedAction S T alpha 0 b = lRegularizedCostC1 S T 0 b x y ∧
            ∀ delta : Real → M,
              ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
              delta 0 = x → delta b = y →
              lRegularizedAction S T alpha 0 b ≤ lRegularizedAction S T delta 0 b := by
  obtain ⟨gamma, m, t, p, uLim, _beta, _u, hgamma, hga, hgb, hcost,
      hmin, htmono, ht0, htlast, hsrc, hrep, _hbeta, _hbetaa, _hbetab,
      _hsrcBeta, _hrepBeta, _hu, _huniformBeta, _hbetaAct⟩ :=
    exists_lRegularizedMinC1 (I := I) S hS T t0 t1 0 b hb.le htime hback x y
      alpha0 halpha0 h00 h0b hreg
  have hmin' : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta 0 = gamma 0 → delta b = gamma b →
      lRegularizedAction S T gamma 0 b ≤ lRegularizedAction S T delta 0 b := by
    intro delta hdelta hda hdb
    exact hmin delta hdelta (hda.trans hga) (hdb.trans hgb)
  have hc1 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma
      (Icc (0 : Real) b) :=
    lMinCurve_c1 (I := I) S hS T 0 b hb t htmono ht0 htlast p gamma
      hgamma uLim hsrc hrep hreg hmin'
  have hsol : ∀ s ∈ Ioo (0 : Real) b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) gamma
            (fun r ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) s) s ∧
        covDerivAlong (I := I) (S.metric (T - s ^ 2)) gamma
            (fun r ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) s =
          lRegularizedAccel S T s (gamma s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s) :=
    lMinCurve_regularity (I := I) S hS T 0 b hb t htmono ht0 htlast p gamma
      hgamma uLim hsrc hrep hreg hmin'
  obtain ⟨alpha, halpha, e, he, halphaSolution⟩ :=
    exists_lRegularizedExtOn (I := I) S hS T 0 b hb gamma hc1 hreg hsol
  have ha0 : alpha 0 = x :=
    (halpha ⟨le_rfl, hb.le⟩).trans hga
  have hab : alpha b = y :=
    (halpha ⟨hb.le, le_rfl⟩).trans hgb
  have haction : lRegularizedAction S T alpha 0 b = lRegularizedAction S T gamma 0 b := by
    apply lRegularizedAction_congr (I := I) S T alpha gamma 0 b
    intro s hs
    have hs' : s ∈ Ioo (0 : Real) b := by
      simpa only [uIoo_of_le hb.le] using hs
    exact halpha ⟨hs'.1.le, hs'.2.le⟩
  let Z : TangentSpace I x :=
    (2 : Real)⁻¹ • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha 0
  have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha 0 = 2 • Z := by
    have hreal : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha 0 = (2 : Real) • Z := by
      simp only [Z]
      exact (smul_inv_smul₀ (by norm_num : (2 : Real) ≠ 0) _).symm
    exact hreal.trans (Nat.cast_smul_eq_nsmul Real 2 Z)
  have hcurve : IsLRegularizedCurveOn S D T alpha (Icc (0 : Real) b) x Z :=
    ⟨ha0, hvel, fun s hs ↦ halphaSolution s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hcurveOpen :
      IsLRegularizedCurveOn S D T alpha (Ioo (-e) (b + e)) x Z := by
    refine ⟨ha0, hvel, ?_⟩
    simpa only [IsLRegularizedGeodesicOn, zero_sub] using halphaSolution
  have h0Open : (0 : Real) ∈ Ioo (-e) (b + e) := by
    constructor <;> linarith
  have hbOpen : b ∈ Ioo (-e) (b + e) := by
    constructor <;> linarith
  have hbDom : b ∈ lRegularizedDomain S D T x Z :=
    ⟨alpha, Ioo (-e) (b + e), isOpen_Ioo, isPreconnected_Ioo,
      h0Open, hbOpen, hcurveOpen⟩
  have hmax : Set.EqOn (lRegularizedCurve S D T x Z) alpha (Icc (0 : Real) b) :=
    lRegularizedCurve_eqIcc S hS T b e hb.le he hcurveOpen
  refine ⟨alpha, Z, hcurve, hbDom, hmax, hab, haction.trans hcost, ?_⟩
  intro delta hdelta hda hdb
  rw [haction]
  exact hmin delta hdelta hda hdb

theorem exists_lMinimizer
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T t0 t1 tau : Real) (htau : 0 < tau)
    (htime : Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Icc (0 : Real) (Real.sqrt tau),
      T - s ^ 2 ∈ Icc t0 t1)
    (x y : M) (alpha0 : Real → M)
    (halpha0 : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha0)
    (h00 : alpha0 0 = x) (h0t : alpha0 (Real.sqrt tau) = y)
    (hreg : ∀ s ∈ Icc (0 : Real) (Real.sqrt tau),
      T - s ^ 2 ∈ D.regular) :
    ∃ (alpha : Real → M) (Z : TangentSpace I x),
      IsLRegularizedCurveOn S D T alpha (Icc (0 : Real) (Real.sqrt tau)) x Z ∧
        Set.EqOn (lRegularizedCurve S D T x Z) alpha
            (Icc (0 : Real) (Real.sqrt tau)) ∧
          (Z, tau) ∈ lExpPosDom S D T x ∧
            lExp S D T x Z tau = y ∧
              alpha (Real.sqrt tau) = y ∧
              lLength S T (squareRootReparametrization alpha) 0 tau = lCost S T x y tau ∧
              ∀ delta : Real → M,
                ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
                delta 0 = x → delta (Real.sqrt tau) = y →
                lLength S T (squareRootReparametrization alpha) 0 tau ≤
                  lLength S T (squareRootReparametrization delta) 0 tau := by
  have hsqrt : 0 < Real.sqrt tau := Real.sqrt_pos.2 htau
  obtain ⟨alpha, Z, hcurve, hbDom, hmax, hend, hcost, hmin⟩ :=
    exists_lRegularizedMinOn (I := I) S hS T t0 t1 (Real.sqrt tau) hsqrt
      htime hback x y alpha0 halpha0 h00 h0t hreg
  have hdom : (Z, tau) ∈ lExpPosDom S D T x :=
    (mem_lExpPosDom S T x Z tau).2 ⟨htau, htau.le, hbDom⟩
  have hExp : lExp S D T x Z tau = y := by
    have heq := hmax ⟨Real.sqrt_nonneg tau, le_rfl⟩
    have heq' : lExp S D T x Z tau = alpha (Real.sqrt tau) := by
      simpa only [lExp] using heq
    exact heq'.trans hend
  refine ⟨alpha, Z, hcurve, hmax, hdom, hExp, hend, ?_, ?_⟩
  · calc
      lLength S T (squareRootReparametrization alpha) 0 tau =
          lRegularizedAction S T alpha 0 (Real.sqrt tau) :=
        lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T alpha tau htau.le
      _ = lRegularizedCostC1 S T 0 (Real.sqrt tau) x y := hcost
      _ = lCost S T x y tau :=
        (lCost_eq_regularity (I := I) S T x y tau htau.le).symm
  · intro delta hdelta hd0 hdt
    rw [lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T alpha tau htau.le,
      lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T delta tau htau.le]
    exact hmin delta hdelta hd0 hdt


omit [NeZero (Module.finrank Real E)] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_lRegularizedAction_minimizer
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (hMet : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hSc : ScalarContinuousOn (I := I) (M := M) S D)
    {T u v : ℝ} (huv : u < v)
    (hreg : ∀ r ∈ Icc u v, T - r ^ 2 ∈ D.regular)
    {x y : M} (alpha0 : ℝ → M)
    (halpha0 : Manifold.absolutelyContinuousOnInterval I alpha0 u v)
    (hstart : alpha0 u = x) (hend : alpha0 v = y)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T alpha0) volume u v) :
    ∃ gamma : ℝ → M, gamma u = x ∧ gamma v = y ∧
      Manifold.absolutelyContinuousOnInterval I gamma u v ∧
      IntervalIntegrable (lRegularizedLagrangian S T gamma) volume u v ∧
      ∀ delta, Manifold.absolutelyContinuousOnInterval I delta u v → delta u = x → delta v = y →
        IntervalIntegrable (lRegularizedLagrangian S T delta) volume u v →
        lRegularizedAction S T gamma u v ≤ lRegularizedAction S T delta u v := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hclock : ∀ r ∈ Icc u v, T - r ^ 2 ∈ D.carrier :=
    fun r hr => D.regular_subset (hreg r hr)
  obtain ⟨alpha1, halpha1, halpha1u, halpha1v, _, _, _⟩ :=
    exists_lRegularizedAction_c1_lt_const_nhds_endpoints S hMet hSc T u v huv.le
      alpha0 halpha0 hint hclock (by norm_num : (0 : ℝ) < 1)
  obtain ⟨gamma, hgamma, hgammaU, hgammaV, _, hminC1⟩ :=
    exists_lRegularizedMinC1_of_compact_action_sublevel_of_spatial_derivatives
      S hS T huv D.regular D.regular_subset hreg
      (fun r hr => hreg r (Ioo_subset_Icc_self hr))
      (fun p => ((DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_smooth hS.smoothMetric p
        (K := interior (extChartAt I p).target) Subset.rfl).fderiv_snd
        (G := fun t y => DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p (t, y))
        isOpen_interior (m := 0) (by simp)).continuousOn)
      (fun p => ((chartScalFun_smooth S hS p).fderiv_snd
        (G := fun t y => DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar t) y)
        isOpen_interior (m := 0) (by simp)).continuousOn)
      x y alpha1 halpha1 (halpha1u.trans hstart) (halpha1v.trans hend) Set.univ isCompact_univ
      (fun _ _ _ _ _ _ _ => mem_univ _)
  have hgammaAC : Manifold.absolutelyContinuousOnInterval I gamma u v :=
    Manifold.absolutelyContinuousOnInterval_of_contMDiffOn
      (I := I) (gamma := gamma) (a := u) (b := v) hgamma.contMDiffOn
  have hgammaInt : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume u v :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one S hMet hSc T u v huv.le
      gamma hgamma.contMDiffOn hreg
  refine ⟨gamma, hgammaU, hgammaV, hgammaAC, hgammaInt, ?_⟩
  intro delta hdelta hdeltaU hdeltaV hdeltaInt
  obtain ⟨beta, hbeta, hbetaU, hbetaV, hbetaAct⟩ :=
    exists_lRegularizedAction_c1_approx_of_absolutelyContinuousOnInterval S hMet hSc T u v
      huv.le delta hdelta hdeltaInt hclock
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hbetaAct
  exact Eventually.of_forall fun n =>
    hminC1 (beta n) (hbeta n) ((hbetaU n).trans hdeltaU) ((hbetaV n).trans hdeltaV)

end DifferentialGeometry.RicciFlow.Perelman

end
