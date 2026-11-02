import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.Existence
import DifferentialGeometry.Geometry.Metric.Defs
import DifferentialGeometry.Analysis.Integration.Integral.ParametricIntervalContinuity

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology Interval

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [CompactSpace M] in
theorem lRegularizedLag_time_cont
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (alpha : Real → M)
    (halpha : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha) :
    ContinuousOn
      (fun q : Real × Real ↦ lRegularizedLagrangian S q.1 alpha q.2)
      {q : Real × Real | q.1 - q.2 ^ 2 ∈ D.regular} := by
  let U : Set (Real × Real) :=
    {q : Real × Real | q.1 - q.2 ^ 2 ∈ D.regular}
  let P := {q : Real × Real // q ∈ U}
  let timeLift : P → {t : Real // t ∈ D.carrier} := fun q ↦
    ⟨q.1.1 - q.1.2 ^ 2, D.regular_subset q.2⟩
  let velocityLift : P → TangentBundle I M := fun q ↦
    ⟨alpha q.1.2, lVelocity (I := I) alpha q.1.2⟩
  have htime : Continuous timeLift := by
    exact (((continuous_fst.comp continuous_subtype_val).sub
      ((continuous_snd.comp continuous_subtype_val).pow 2)).subtype_mk _)
  have hvel : Continuous velocityLift := by
    exact
      (DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.continuous_tangentMap_unitLift
        (I := I) (M := M) (n := (1 : WithTop ℕ∞)) (by simp) halpha).comp
        (continuous_snd.comp continuous_subtype_val)
  have hbase : Continuous (fun q : P ↦ alpha q.1.2) :=
    halpha.continuous.comp (continuous_snd.comp continuous_subtype_val)
  have hquad :=
    metricTimeBundleQuad_cont_of_metricFamilySmoothOn
      (I := I) (M := M) S.family.metric hS.smoothMetric
      (K := D.carrier) (fun _ ht ↦ ht)
  have hkin0 := hquad.comp (htime.prodMk hvel)
  have hkin : Continuous (fun q : P ↦
      (S.base.metric (q.1.1 - q.1.2 ^ 2)).inner (alpha q.1.2)
        (lVelocity (I := I) alpha q.1.2)
        (lVelocity (I := I) alpha q.1.2)) := by
    have heq : (DifferentialGeometry.metricTimeBundleQuad
        (I := I) S.family.metric D.carrier ∘ fun q : P ↦
          (timeLift q, velocityLift q)) = fun q : P ↦
        (S.base.metric (q.1.1 - q.1.2 ^ 2)).inner (alpha q.1.2)
          (lVelocity (I := I) alpha q.1.2)
          (lVelocity (I := I) alpha q.1.2) := by
      funext q
      rfl
    rw [heq] at hkin0
    exact hkin0
  let hSc : ScalarContinuousOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  have hscalar := hSc.continuous_subtype.comp (htime.prodMk hbase)
  have hlag : Continuous (fun q : P ↦
      (1 / 2 : Real) *
          (S.base.metric (q.1.1 - q.1.2 ^ 2)).inner (alpha q.1.2)
            (lVelocity (I := I) alpha q.1.2)
            (lVelocity (I := I) alpha q.1.2) +
        2 * q.1.2 ^ 2 * S.scalar (q.1.1 - q.1.2 ^ 2) (alpha q.1.2)) :=
    continuous_const.mul hkin |>.add
      ((continuous_const.mul
        ((continuous_snd.comp continuous_subtype_val).pow 2)).mul hscalar)
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : U.domRestrict (fun q : Real × Real ↦
      lRegularizedLagrangian S q.1 alpha q.2) = fun q : P ↦
        (1 / 2 : Real) *
            (S.base.metric (q.1.1 - q.1.2 ^ 2)).inner (alpha q.1.2)
              (lVelocity (I := I) alpha q.1.2)
              (lVelocity (I := I) alpha q.1.2) +
          2 * q.1.2 ^ 2 * S.scalar (q.1.1 - q.1.2 ^ 2) (alpha q.1.2) := by
    funext q
    rfl
  change Continuous (U.domRestrict (fun q : Real × Real ↦
    lRegularizedLagrangian S q.1 alpha q.2))
  rw [heq]
  exact hlag

theorem lRegularizedTime_nhds (D : RealTimeInterval) (T a b : Real)
    (hreg : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.regular) :
    ∀ᶠ R in nhds T, ∀ s ∈ uIcc a b, R - s ^ 2 ∈ D.regular := by
  let J₀ : Set Real := (fun s : Real ↦ T - s ^ 2) '' uIcc a b
  have hJ₀c : IsCompact J₀ :=
    isCompact_uIcc.image_of_continuousOn
      (continuous_const.sub (continuous_id.pow 2)).continuousOn
  have hJ₀regularity : J₀ ⊆ D.regular := by
    rintro _ ⟨s, hs, rfl⟩
    exact hreg s hs
  obtain ⟨delta, hdelta, hthick⟩ :=
    hJ₀c.exists_thickening_subset_open D.regular_isOpen hJ₀regularity
  filter_upwards [Metric.ball_mem_nhds T hdelta] with R hR s hs
  apply hthick
  apply Metric.mem_thickening_iff.mpr
  refine ⟨T - s ^ 2, ⟨s, hs, rfl⟩, ?_⟩
  rw [Metric.mem_ball] at hR
  simpa only [dist_sub_right] using hR

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [CompactSpace M] in
theorem lRegularizedAction_T_cont
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) (alpha : Real → M)
    (halpha : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha)
    (hreg : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.regular) :
    ContinuousAt (fun R ↦ lRegularizedAction S R alpha a b) T := by
  obtain ⟨V, hVsub, hVopen, hTV⟩ := mem_nhds_iff.mp
    (lRegularizedTime_nhds D T a b hreg)
  have hlag := lRegularizedLag_time_cont (I := I) S hS alpha halpha
  have hlagV : ContinuousOn
      (fun q : ℝ × ℝ => lRegularizedLagrangian S q.1 alpha q.2)
      (V ×ˢ [[a, b]]) :=
    hlag.mono (by
      intro q hq
      exact hVsub hq.1 q.2 hq.2)
  have hcont : ContinuousOn
      (fun R => ∫ s in a..b, lRegularizedLagrangian S R alpha s) V :=
    intervalIntegral.continuousOn_integral_of_continuousOn_prod hVopen hlagV
  simpa only [lRegularizedAction] using hcont.continuousAt (hVopen.mem_nhds hTV)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank Real E)] in
theorem lCost_lt_T_event
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {Tn : Nat → Real} {T tau : Real} (hTn : Tendsto Tn atTop (nhds T))
    (htau : 0 < tau) (x y : M) (alpha : Real → M)
    (halpha : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha)
    (halpha0 : alpha 0 = x) (halphab : alpha (Real.sqrt tau) = y)
    (hreg : ∀ s ∈ Icc (0 : Real) (Real.sqrt tau),
      T - s ^ 2 ∈ D.regular) (A : Real)
    (hA : lRegularizedAction S T alpha 0 (Real.sqrt tau) < A) :
    ∀ᶠ n in atTop, lCost S (Tn n) x y tau < A := by
  have hb0 : 0 < Real.sqrt tau := Real.sqrt_pos.2 htau
  have hregU : ∀ s ∈ uIcc (0 : Real) (Real.sqrt tau),
      T - s ^ 2 ∈ D.regular := by
    simpa only [uIcc_of_le hb0.le] using hreg
  have hregEvent : ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : Real) (Real.sqrt tau),
      Tn n - s ^ 2 ∈ D.regular := by
    have hnh := lRegularizedTime_nhds D T 0 (Real.sqrt tau) hregU
    filter_upwards [hTn.eventually hnh] with n hn
    simpa only [uIcc_of_le hb0.le] using hn
  have hactEvent : ∀ᶠ n in atTop,
      lRegularizedAction S (Tn n) alpha 0 (Real.sqrt tau) < A :=
    ((lRegularizedAction_T_cont (I := I) S hS T 0 (Real.sqrt tau) alpha halpha
      hregU).tendsto.comp hTn).eventually (Iio_mem_nhds hA)
  filter_upwards [hregEvent, hactEvent] with n hnRegularity hnAct
  rw [lCost_eq_regularity (I := I) S (Tn n) x y tau htau.le]
  have htime : Icc (Tn n - tau) (Tn n) ⊆ D.carrier := by
    intro r hr
    have hnonneg : 0 ≤ Tn n - r := by linarith [hr.2]
    have hle : Tn n - r ≤ tau := by linarith [hr.1]
    have hsqrt : Real.sqrt (Tn n - r) ∈ Icc (0 : Real) (Real.sqrt tau) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hle⟩
    have hregR := hnRegularity (Real.sqrt (Tn n - r)) hsqrt
    have heqR : Tn n - (Real.sqrt (Tn n - r)) ^ 2 = r := by
      rw [Real.sq_sqrt hnonneg]
      ring
    exact D.regular_subset (by simpa only [heqR] using hregR)
  have hback : ∀ s ∈ Icc (0 : Real) (Real.sqrt tau),
      Tn n - s ^ 2 ∈ Icc (Tn n - tau) (Tn n) := by
    intro s hs
    have hsq : s ^ 2 ≤ tau := by
      calc
        s ^ 2 ≤ (Real.sqrt tau) ^ 2 :=
          (sq_le_sq₀ hs.1 hb0.le).2 hs.2
        _ = tau := Real.sq_sqrt htau.le
    exact ⟨by linarith, by nlinarith [sq_nonneg s]⟩
  exact (lRegularizedCostC1_le (I := I) S hS
    (Tn n) (Tn n - tau) (Tn n) 0 (Real.sqrt tau) hb0.le
    htime hback x y alpha halpha halpha0 halphab hnRegularity).trans_lt hnAct

end DifferentialGeometry.RicciFlow.Perelman

end
