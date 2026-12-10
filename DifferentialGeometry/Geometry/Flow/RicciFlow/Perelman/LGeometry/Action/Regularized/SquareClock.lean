module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
public import DifferentialGeometry.Analysis.Calculus.Sqrt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Basic

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Set MeasureTheory
open scoped _root_.Manifold ContDiff

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem lVelocity_comp_of_hasDerivAt
    (alpha : ℝ → M) {f : ℝ → ℝ} {c s : ℝ}
    (halpha : MDifferentiableAt 𝓘(ℝ, ℝ) I alpha (f s))
    (hf : HasDerivAt f c s) :
    DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha ∘ f) s =
      c • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (f s) := by
  have hfm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f s :=
    mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt
  have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
    (f := f) (g := alpha) s halpha hfm
  have hfval : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f s) (1 : ℝ) = c := by
    rw [mfderiv_eq_fderiv]
    exact hf.deriv
  have hchain1 := congrArg (fun L => L (1 : ℝ)) hchain
  have hcompval :
      ((mfderiv 𝓘(ℝ, ℝ) I alpha (f s)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f s)) (1 : ℝ) =
        (mfderiv 𝓘(ℝ, ℝ) I alpha (f s)) c := by
    with_unfolding_all
      exact congrArg (mfderiv 𝓘(ℝ, ℝ) I alpha (f s)) hfval
  have hlin : (mfderiv 𝓘(ℝ, ℝ) I alpha (f s)) c =
      c • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (f s) := by
    have h := (tangentLinearMapToModel (mfderiv 𝓘(ℝ, ℝ) I alpha (f s))).map_smul c (1 : ℝ)
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) (alpha (f s))).injective
    simpa only [smul_eq_mul, mul_one, DifferentialGeometry.Geometry.Metric.Defs.lVelocity, tangentLinearMapToModel_apply,
      tangentSpaceModelContinuousLinearEquiv_apply,
      tangentSpaceModelContinuousLinearEquiv_symm_apply, map_smul] using h
  with_unfolding_all exact (hchain1.trans hcompval).trans hlin

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lRegularizedLagrangian_sqrt_sub_sq_mul
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r)
    (alpha : ℝ → M) (halpha : MDifferentiableAt 𝓘(ℝ, ℝ) I alpha r) :
    lRegularizedLagrangian S 0 (fun s => alpha (Real.sqrt (s ^ 2 - d)))
        (Real.sqrt (r ^ 2 + d)) * (r / Real.sqrt (r ^ 2 + d)) =
      (Real.sqrt (r ^ 2 + d) / r) * lRegularizedLagrangian S (-d) alpha r := by
  let s : ℝ := Real.sqrt (r ^ 2 + d)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = r ^ 2 + d := Real.sq_sqrt (by positivity)
  have hinner : s ^ 2 - d = r ^ 2 := by rw [hs2]; ring
  have hinverse : Real.sqrt (s ^ 2 - d) = r := by rw [hinner, Real.sqrt_sq hr.le]
  have hclock : HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 - d)) (s / r) s := by
    have h := ((hasDerivAt_pow 2 s).sub_const d).sqrt
      (show s ^ 2 - d ≠ 0 by rw [hinner]; positivity)
    convert h using 1
    simp only [hinverse, Nat.reduceSub, pow_one]
    field_simp [hr.ne']
    ring
  have halpha' : MDifferentiableAt 𝓘(ℝ, ℝ) I alpha (Real.sqrt (s ^ 2 - d)) := by
    simpa only [hinverse] using halpha
  have hvel := lVelocity_comp_of_hasDerivAt alpha
    (f := fun u : ℝ => Real.sqrt (u ^ 2 - d)) (s := s) halpha' hclock
  change lRegularizedLagrangian S 0 (fun u => alpha (Real.sqrt (u ^ 2 - d))) s *
    (r / s) = (s / r) * lRegularizedLagrangian S (-d) alpha r
  have htime : 0 - s ^ 2 = -d - r ^ 2 := by rw [hs2]; ring
  dsimp only [lRegularizedLagrangian]
  simp only [Function.comp_def] at hvel
  rw [hvel]
  simp_rw [hinverse, htime]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hkin := congrArg
    (fun u : ℝ => (S.metric (-d - r ^ 2)).inner (alpha u)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha u) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha u)) hinverse
  field_simp [hr.ne', hspos.ne']
  nlinarith only [hkin]

theorem lRegularizedAction_sqrt_sub_sq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {d a c : ℝ}
    (hd : 0 ≤ d) (ha : 0 < a) (hac : a ≤ c)
    (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha) :
    lRegularizedAction S 0 (fun s => alpha (Real.sqrt (s ^ 2 - d)))
      (Real.sqrt (a ^ 2 + d)) (Real.sqrt (c ^ 2 + d)) =
      ∫ r in a..c, (Real.sqrt (r ^ 2 + d) / r) *
        lRegularizedLagrangian S (-d) alpha r := by
  have hchange := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun r : ℝ => Real.sqrt (r ^ 2 + d))
    (f' := fun r : ℝ => r / Real.sqrt (r ^ 2 + d))
    (g := lRegularizedLagrangian S 0 (fun s => alpha (Real.sqrt (s ^ 2 - d))))
    (a := a) (b := c)
    (by fun_prop)
    (by
      intro r hr
      have hrpos : 0 < r := ha.trans (by simpa only [min_eq_left hac] using hr.1)
      have hrad : 0 < r ^ 2 + d := by positivity
      have hsqrt : 0 < Real.sqrt (r ^ 2 + d) := Real.sqrt_pos.mpr hrad
      have h := ((hasDerivAt_pow 2 r).add_const d).sqrt hrad.ne'
      convert h using 1
      simp only [Nat.reduceSub, pow_one]
      field_simp [hsqrt.ne']
      ring)
    (by
      intro r hr
      have hrpos : 0 < r := ha.trans (by simpa only [min_eq_left hac] using hr.1)
      exact div_nonneg hrpos.le (Real.sqrt_nonneg _))
  refine hchange.symm.trans ?_
  apply intervalIntegral.integral_congr
  intro r hr
  have hrpos : 0 < r := ha.trans_le (by simpa only [min_eq_left hac] using hr.1)
  simpa only [Function.comp_def] using lRegularizedLagrangian_sqrt_sub_sq_mul S hd hrpos
    alpha ((halpha.mdifferentiable (by simp)).mdifferentiableAt)

variable [T2Space M]

theorem lRegularizedAction_sqrt_sub_sq_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) {d a c : ℝ}
    (hd : 0 ≤ d) (ha : 0 < a) (hac : a ≤ c)
    (hcarrier : ∀ r ∈ Icc a c, -d - r ^ 2 ∈ D.carrier)
    (hscalar : ∀ r ∈ Icc a c, ∀ x : M, 0 ≤ S.scalar (-d - r ^ 2) x)
    (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha) :
    lRegularizedAction S 0 (fun s => alpha (Real.sqrt (s ^ 2 - d)))
      (Real.sqrt (a ^ 2 + d)) (Real.sqrt (c ^ 2 + d)) ≤
      (Real.sqrt (a ^ 2 + d) / a) * lRegularizedAction S (-d) alpha a c := by
  rw [lRegularizedAction_sqrt_sub_sq S hd ha hac alpha halpha]
  have hlag : ContinuousOn (lRegularizedLagrangian S (-d) alpha) (Icc a c) := by
    have h := lRegularizedLagrangian_continuousOn_carrier S hS alpha halpha
    simpa only [Function.comp_def, id_eq] using
      h.comp (continuous_const.prodMk continuous_id).continuousOn hcarrier
  have hweight : ContinuousOn (fun r : ℝ => Real.sqrt (r ^ 2 + d) / r) (Icc a c) := by
    have hnum : Continuous (fun r : ℝ => Real.sqrt (r ^ 2 + d)) := by fun_prop
    exact hnum.continuousOn.div continuousOn_id
      (fun r hr => (ha.trans_le hr.1).ne')
  have hint := intervalIntegral.integral_mono_on (μ := volume) hac
    ((hweight.mul hlag).intervalIntegrable_of_Icc hac)
    ((hlag.intervalIntegrable_of_Icc hac).const_mul (Real.sqrt (a ^ 2 + d) / a))
    (fun r hr => mul_le_mul_of_nonneg_right (Real.sqrt_sq_add_div_le hd ha hr.1) (by
      dsimp only [lRegularizedLagrangian]
      exact add_nonneg
        (mul_nonneg (by norm_num) (DifferentialGeometry.metric_inner_self_nonneg _ _ _))
        (mul_nonneg (by positivity) (hscalar r hr (alpha r)))))
  rw [intervalIntegral.integral_const_mul] at hint
  exact hint

end DifferentialGeometry.RicciFlow.Perelman

section SquareRootShift

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Set MeasureTheory
open scoped _root_.Manifold ContDiff

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lRegularizedAction_sqrt_add_sq_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {d a c : ℝ} (hd : 0 < d) (ha : 0 < a) (hac : a ≤ c)
    (hcarrier : ∀ r ∈ Icc a c, -d - r ^ 2 ∈ D.carrier)
    (hscalar : ∀ r ∈ Icc a c, ∀ x : M, 0 ≤ S.scalar (-d - r ^ 2) x)
    (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha) :
    lRegularizedAction S (-d) (fun r => alpha (Real.sqrt (r ^ 2 + d))) a c ≤
      lRegularizedAction S 0 alpha
        (Real.sqrt (a ^ 2 + d)) (Real.sqrt (c ^ 2 + d)) := by
  let beta : ℝ → M := fun r => alpha (Real.sqrt (r ^ 2 + d))
  have hclock : ContDiff ℝ 1 (fun r : ℝ => Real.sqrt (r ^ 2 + d)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt (fun r => by positivity)
  have hbeta : ContMDiff 𝓘(ℝ, ℝ) I 1 beta := halpha.comp hclock.contMDiff
  have hsqrtOrder : Real.sqrt (a ^ 2 + d) ≤ Real.sqrt (c ^ 2 + d) := by
    apply Real.sqrt_le_sqrt
    exact add_le_add_left (pow_le_pow_left₀ ha.le hac 2) d
  have hinverse : Set.EqOn
      (fun s => beta (Real.sqrt (s ^ 2 - d))) alpha
      (uIoo (Real.sqrt (a ^ 2 + d)) (Real.sqrt (c ^ 2 + d))) := by
    intro s hs
    have hs0 : Real.sqrt (a ^ 2 + d) < s := by
      simpa only [min_eq_left hsqrtOrder] using hs.1
    have hspos : 0 < s := lt_of_le_of_lt (Real.sqrt_nonneg _) hs0
    have hsquare : a ^ 2 + d ≤ s ^ 2 := by
      calc
        a ^ 2 + d = (Real.sqrt (a ^ 2 + d)) ^ 2 :=
          (Real.sq_sqrt (add_nonneg (sq_nonneg a) hd.le)).symm
        _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs0.le 2
    have hrad : 0 ≤ s ^ 2 - d := by nlinarith [sq_nonneg a]
    dsimp only [beta]
    rw [Real.sq_sqrt hrad, sub_add_cancel, Real.sqrt_sq hspos.le]
  have haction :
      lRegularizedAction S 0 (fun s => beta (Real.sqrt (s ^ 2 - d)))
        (Real.sqrt (a ^ 2 + d)) (Real.sqrt (c ^ 2 + d)) =
      lRegularizedAction S 0 alpha
        (Real.sqrt (a ^ 2 + d)) (Real.sqrt (c ^ 2 + d)) :=
    lRegularizedAction_congr S 0 _ _ _ _ hinverse
  have hid := lRegularizedAction_sqrt_sub_sq S hd.le ha hac beta hbeta
  have hlag : ContinuousOn (lRegularizedLagrangian S (-d) beta) (Icc a c) := by
    have h := lRegularizedLagrangian_continuousOn_carrier S hS beta hbeta
    simpa only [Function.comp_def, id_eq] using
      h.comp (continuous_const.prodMk continuous_id).continuousOn hcarrier
  have hweight : ContinuousOn (fun r : ℝ => Real.sqrt (r ^ 2 + d) / r) (Icc a c) := by
    have hnum : Continuous (fun r : ℝ => Real.sqrt (r ^ 2 + d)) := by fun_prop
    exact hnum.continuousOn.div continuousOn_id
      (fun r hr => (ha.trans_le hr.1).ne')
  have hint := intervalIntegral.integral_mono_on (μ := volume) hac
    (hlag.intervalIntegrable_of_Icc hac)
    ((hweight.mul hlag).intervalIntegrable_of_Icc hac) (fun r hr => by
      have hrpos : 0 < r := ha.trans_le hr.1
      have hratio : 1 ≤ Real.sqrt (r ^ 2 + d) / r := by
        apply (le_div_iff₀ hrpos).mpr
        simpa only [one_mul] using
          (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hd.le) :
            r ≤ Real.sqrt (r ^ 2 + d))
      have hnonneg : 0 ≤ lRegularizedLagrangian S (-d) beta r := by
        dsimp only [lRegularizedLagrangian]
        exact add_nonneg
          (mul_nonneg (by norm_num) (metric_inner_self_nonneg _ _ _))
          (mul_nonneg (by positivity) (hscalar r hr (beta r)))
      simpa only [one_mul, Pi.mul_apply] using mul_le_mul_of_nonneg_right hratio hnonneg)
  change lRegularizedAction S (-d) beta a c ≤ _
  exact hint.trans_eq (hid.symm.trans haction)

end DifferentialGeometry.RicciFlow.Perelman

end

end SquareRootShift
