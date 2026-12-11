module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.SweptAnnulus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.MetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.SlopeEstimateReduction
public import DifferentialGeometry.Geometry.Metric.CompactConvexSourceLipschitz
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.CompactIntegral

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [CompactSpace M] [I.Boundaryless] in
theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.riemannianAreaDensity_sweptAnnulus_metric_le
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) {s t : ℝ} (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (hst : s < t)
    (z : ℂ) (hz : z.re ∈ Ioo (0 : ℝ) 1) :
    Geometry.riemannianAreaDensity (B.family.metric t)
        (fun w : ℂ => c.lift w.im (s + (t - s) * w.re)) z ≤
      (Real.exp (2 * B.B₀ * (t - s)) * (t - s)) *
        (Real.sqrt (c.normSq B.family.metric (c.velocity (I := I) (Icc a b))
          z.im (s + (t - s) * z.re)) *
            c.speed B.family.metric z.im (s + (t - s) * z.re)) := by
  let tau := s + (t - s) * z.re
  have htau : tau ∈ Icc s t := by
    dsimp only [tau]
    constructor <;> nlinarith [hz.1, hz.2]
  have htauab : tau ∈ Icc a b := ⟨hs.1.trans htau.1, htau.2.trans ht.2⟩
  have hmetric (p : M) (v : TangentSpace I p) :
      (B.family.metric t).inner p v v ≤
        Real.exp (2 * B.B₀ * (t - s)) * (B.family.metric tau).inner p v v := by
    have h := B.inner_le_exp_mul_inner ⟨hs.1.trans ht.1, ht.2⟩ htauab p v
    rw [abs_of_nonneg (sub_nonneg.mpr htau.2)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_left htau.1 t) (mul_nonneg (by norm_num) B.B₀_nonneg)))
      (DifferentialGeometry.metric_inner_self_nonneg _ _ _))
  have hmetricArea := Geometry.riemannianAreaDensity_metric_upper
    (B.family.metric tau) (B.family.metric t) (Real.exp_pos (2 * B.B₀ * (t - s)))
    hmetric (fun w : ℂ => c.lift w.im (s + (t - s) * w.re)) z
  have hpoint := c.riemannianAreaDensity_sweptAnnulus_le (B.family.metric tau) hc hs ht hst z hz
  have hle := hmetricArea.trans (mul_le_mul_of_nonneg_left hpoint (Real.exp_pos _).le)
  simpa only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.normSq, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.speed, tau, mul_assoc] using hle

private theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.annulusArea_sweptAnnulus_le_of_lt
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) {s t : ℝ} (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (hst : s < t) :
    DifferentialGeometry.Geometry.Measure.annulusArea (B.family.metric t) (c.sweptAnnulus (B.family.metric t) hc hs ht).map ≤
      Real.exp (2 * B.B₀ * (t - s)) *
        ∫ v in s..t, c.sweptDensity B.family.metric (Icc a b) v := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let A := c.sweptAnnulus (B.family.metric t) hc hs ht
  let U : ℂ → M := fun z => c.lift z.im (s + (t - s) * z.re)
  let f := Geometry.riemannianAreaDensity (B.family.metric t) U
  let tau : ℝ → ℝ := fun v => s + (t - s) * v
  let C : ℝ := Real.exp (2 * B.B₀ * (t - s))
  let q : ℝ × ℝ → ℝ := fun p =>
    Real.sqrt (c.normSq B.family.metric (c.velocity (I := I) (Icc a b)) p.1 p.2) *
      c.speed B.family.metric p.1 p.2
  have hq : ContinuousOn q (univ ×ˢ Icc a b) := c.continuousOn_sweptIntegrand B hc
  have htaumem (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : tau v ∈ Icc a b := by
    dsimp only [tau]
    constructor
    · nlinarith [hv.1, hs.1]
    · nlinarith [hv.2, ht.2]
  have hconv : Convex ℝ Analysis.unitSquare :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hext : EqOn (DifferentialGeometry.Geometry.Measure.annulusExtension A.map) U Analysis.unitSquare := by
    intro z hz
    rw [DifferentialGeometry.Geometry.Measure.annulusExtension_agrees _ hz]
    rfl
  have hjac : DifferentialGeometry.Geometry.Measure.parametricJacobian (B.family.metric t)
      (DifferentialGeometry.Geometry.Measure.annulusExtension A.map) Analysis.unitSquare =ᵐ[volume.restrict Analysis.unitSquare]
        f := by
    filter_upwards [ae_restrict_mem (show MeasurableSet Analysis.unitSquare by
        unfold Analysis.unitSquare; measurability),
      DifferentialGeometry.Geometry.Measure.parametricJacobian_ae_eq_riemannianAreaDensity_of_convex
        (B.family.metric t) U hconv] with z hz hzdensity
    exact (DifferentialGeometry.Geometry.Measure.parametricJacobian_congr_on (B.family.metric t) hext hz).trans hzdensity
  have hf : IntegrableOn f Analysis.unitSquare := A.integrable_jacobian.congr hjac
  have harea : DifferentialGeometry.Geometry.Measure.annulusArea (B.family.metric t) A.map =
      ∫ z in Analysis.unitSquare, f z := integral_congr_ae hjac
  have hprod : Integrable (fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact Analysis.integrable_unitSquare_coordinates hf
  have hS : ContinuousOn (fun v => c.sweptDensity B.family.metric (Icc a b) v) (Icc a b) := by
    refine (DifferentialGeometry.Analysis.Integration.Measure.Parametric.continuousOn_intervalIntegral_of_continuousOn_compact
      (P := ℝ) (W := ℝ) (K := Icc a b) (a := 0) (b := 1)
      (f := fun t x => q (x, t)) isCompact_Icc (by norm_num : (0 : ℝ) ≤ 1)
      (ContinuousOn.comp (g := q) (t := univ ×ˢ Icc a b)
        (f := fun p : ℝ × ℝ => (p.2, p.1)) (s := Icc a b ×ˢ Icc 0 1)
        hq (continuous_swap.continuousOn.mono (subset_univ _))
        (fun p hp => ⟨mem_univ _, hp.1⟩))).congr ?_
    intro t ht
    simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.sweptDensity]
    dsimp only [q]
  have hR : ContinuousOn (fun v => (C * (t - s)) *
      c.sweptDensity B.family.metric (Icc a b) (tau v)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hS.comp (by fun_prop) htaumem)
  have htime : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), v ∈ Ioo (0 : ℝ) 1 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hbound : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1),
      (∫ theta in Icc (0 : ℝ) 1, f (Complex.measurableEquivRealProd.symm (v, theta))) ≤
        (C * (t - s)) * c.sweptDensity B.family.metric (Icc a b) (tau v) := by
    filter_upwards [htime, hprod.prod_right_ae] with v hv hvint
    have hslice : ContinuousOn (fun theta => q (theta, tau v)) (Icc (0 : ℝ) 1) :=
      hq.comp (by fun_prop) (fun theta _ => ⟨mem_univ _, htaumem v (Ioo_subset_Icc_self hv)⟩)
    have hpoint : ∀ theta : ℝ,
        f (Complex.measurableEquivRealProd.symm (v, theta)) ≤ (C * (t - s)) * q (theta, tau v) :=
      fun theta => c.riemannianAreaDensity_sweptAnnulus_metric_le B hc hs ht hst
        (Complex.measurableEquivRealProd.symm (v, theta)) hv
    calc
      _ ≤ ∫ theta in Icc (0 : ℝ) 1, (C * (t - s)) * q (theta, tau v) :=
        integral_mono_ae hvint (hslice.const_mul _).integrableOn_Icc
          (ae_of_all _ hpoint)
      _ = (C * (t - s)) * c.sweptDensity B.family.metric (Icc a b) (tau v) := by
        rw [integral_const_mul]
        congr 1
        rw [DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.sweptDensity, intervalIntegral.integral_of_le zero_le_one,
          integral_Icc_eq_integral_Ioc]
  rw [harea, Analysis.integral_unitSquare_eq_iterated hf]
  calc
    _ ≤ ∫ v in Icc (0 : ℝ) 1,
        (C * (t - s)) * c.sweptDensity B.family.metric (Icc a b) (tau v) :=
      integral_mono_ae hprod.integral_prod_left hR.integrableOn_Icc hbound
    _ = C * ∫ v in s..t, c.sweptDensity B.family.metric (Icc a b) v := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, mul_assoc]
      congr 1
      have h := intervalIntegral.smul_integral_comp_add_mul
        (c.sweptDensity B.family.metric (Icc a b)) (a := (0 : ℝ)) (b := 1) (t - s) s
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at h
      rw [show s + (t - s) = t by ring] at h
      exact h

theorem _root_.DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.annulusArea_sweptAnnulus_le
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap M) {s t : ℝ} (hc : c.SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    DifferentialGeometry.Geometry.Measure.annulusArea (B.family.metric t) (c.sweptAnnulus (B.family.metric t) hc hs ht).map ≤
      Real.exp (2 * B.B₀ * (t - s)) *
        ∫ v in s..t, c.sweptDensity B.family.metric (Icc a b) v := by
  rcases ht.1.eq_or_lt with hst | hst
  · subst t
    rw [c.annulusArea_sweptAnnulus_self (B.family.metric s) hc hs,
      intervalIntegral.integral_same, mul_zero]
  · exact c.annulusArea_sweptAnnulus_le_of_lt B hc hs ht hst

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    [I.Boundaryless] {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

theorem loopFamilyLeastArea_le_exp_mul_add_integral_sweptDensity
    (B : RicciBackground (I := I) (M := M) D a b)
    (γ : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop M) {s t : ℝ}
    (hγ : (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ≤ Real.exp (2 * B.B₀ * (t - s)) *
      (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
        ∫ v in s..t, (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have htt : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
  have hmetric : DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea (fun _ => B.family.metric t) γ s ≤
      Real.exp (2 * B.B₀ * (t - s)) * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s := by
    by_cases hctr : DifferentialGeometry.Topology.Homotopy.LoopModel.IsContractibleLoop (γ s)
    · exact B.leastArea_le_exp_mul_leastArea_of_le hs htt ht.1 (γ s) hctr
        ((DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.regularLoopSlice γ hγ s hs).isLipschitz (B.family.metric s))
        ((DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.regularLoopSlice γ hγ s hs).isLipschitz (B.family.metric t))
    · rw [DifferentialGeometry.Geometry.Flow.CurveShortening.loopFamilyLeastArea_eq_zero_of_not_isContractibleLoop _ γ s hctr,
        DifferentialGeometry.Geometry.Flow.CurveShortening.loopFamilyLeastArea_eq_zero_of_not_isContractibleLoop _ γ s hctr, mul_zero]
  have hattach := DifferentialGeometry.Geometry.Flow.CurveShortening.loopFamilyLeastArea_le_add_annulusArea (B.family.metric t) γ hγ hs ht
  have harea := (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).annulusArea_sweptAnnulus_le B hγ hs ht
  calc
    DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ t ≤
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea (fun _ => B.family.metric t) γ s +
          DifferentialGeometry.Geometry.Measure.annulusArea (B.family.metric t)
            ((DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptAnnulus (B.family.metric t) hγ hs ht).map := hattach
    _ ≤ Real.exp (2 * B.B₀ * (t - s)) * DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.loopFamilyLeastArea B.family.metric γ s +
        Real.exp (2 * B.B₀ * (t - s)) *
          ∫ v in s..t, (DifferentialGeometry.Geometry.Flow.CurveShortening.curveOfLoopFamily γ).sweptDensity B.family.metric (Icc a b) v :=
      add_le_add hmetric harea
    _ = _ := (mul_add _ _ _).symm

theorem RicciBackground.curveShorteningLeastAreaIntegratedBound
    (B : RicciBackground (I := I) (M := M) D a b) :
    CurveShortening.curveShorteningLeastAreaIntegratedBound B := by
  intro γ hγ _ s hs t ht
  exact loopFamilyLeastArea_le_exp_mul_add_integral_sweptDensity B γ hγ hs ht

theorem RicciBackground.curveShorteningLeastAreaSlope
    (B : RicciBackground (I := I) (M := M) D a b) :
    CurveShortening.curveShorteningLeastAreaSlope B := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact curveShorteningLeastAreaSlope_of_integratedBound B B.curveShorteningLeastAreaIntegratedBound

end

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
