module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Integrability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle MeasureTheory Set
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem curveEnergy_le_two_mul_lRegularizedAction
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hdom : ∀ r ∈ Icc 0 b, (0 : ℝ) - r ^ 2 ∈ D.carrier)
    (hmono : ∀ r ∈ Icc a b, ∀ (x : M) (v : TangentSpace I x),
      (S.metric (-(a ^ 2))).inner x v v ≤
        (S.metric (-(r ^ 2))).inner x v v)
    (hscalar : ∀ r ∈ Icc 0 b, ∀ x : M, 0 ≤ S.scalar (-(r ^ 2)) x) :
    curveEnergy (S.metric (-(a ^ 2))) alpha a b ≤
      2 * lRegularizedAction S 0 alpha 0 b := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hlag (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ lRegularizedLagrangian S 0 alpha r := by
    change 0 ≤ (1 / 2 : ℝ) * lRegularizedSpeedSq S 0 alpha r +
      2 * r ^ 2 * S.scalar (0 - r ^ 2) (alpha r)
    exact add_nonneg
      (mul_nonneg (by norm_num) (lRegularizedSpeedSq_nonneg S 0 alpha r))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r))
        (by simpa only [zero_sub] using hscalar r hr (alpha r)))
  have hcont : ContinuousOn (lRegularizedLagrangian S 0 alpha) (Icc 0 b) := by
    apply (lRegularizedLagrangian_continuousOn_carrier S hS alpha halpha).comp
      (continuous_const.prodMk continuous_id).continuousOn
    intro r hr
    exact hdom r hr
  have hLag : IntervalIntegrable (lRegularizedLagrangian S 0 alpha) volume 0 b :=
    hcont.intervalIntegrable_of_Icc (ha.trans hab)
  have hLagTail : IntervalIntegrable (lRegularizedLagrangian S 0 alpha) volume a b :=
    (hcont.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hab
  have hEint : IntervalIntegrable (fun r => (S.metric (-(a ^ 2))).inner (alpha r)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simpa only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity] using
      DifferentialGeometry.Geometry.Metric.Comparison.integrableOn_inner_mfderiv_self_of_contMDiffOn
        (g := S.metric (-(a ^ 2))) (gamma := alpha) (a := a) (b := b)
        (hgamma := halpha.contMDiffOn)
  have hpoint : ∀ r ∈ Icc a b,
      (S.metric (-(a ^ 2))).inner (alpha r)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) ≤
      2 * lRegularizedLagrangian S 0 alpha r := by
    intro r hr
    have hm := hmono r hr (alpha r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity alpha r)
    change (S.metric (-(a ^ 2))).inner (alpha r) _ _ ≤
      2 * ((1 / 2 : ℝ) * lRegularizedSpeedSq S 0 alpha r +
        2 * r ^ 2 * S.scalar (0 - r ^ 2) (alpha r))
    have hm' : (S.metric (-(a ^ 2))).inner (alpha r)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity alpha r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity alpha r) ≤ lRegularizedSpeedSq S 0 alpha r := by
      simpa only [lRegularizedSpeedSq, zero_sub] using hm
    have hsr : 0 ≤ S.scalar (0 - r ^ 2) (alpha r) := by
      simpa only [zero_sub] using hscalar r ⟨ha.trans hr.1, hr.2⟩ (alpha r)
    nlinarith [mul_nonneg (sq_nonneg r) hsr]
  have hint := intervalIntegral.integral_mono_on hab hEint (hLagTail.const_mul 2) hpoint
  rw [intervalIntegral.integral_const_mul] at hint
  have haction : lRegularizedAction S 0 alpha a b ≤ lRegularizedAction S 0 alpha 0 b := by
    unfold lRegularizedAction
    refine intervalIntegral.integral_mono_interval ha hab le_rfl ?_ hLag
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards with r hr
    exact hlag r ⟨hr.1.le, hr.2⟩
  exact hint.trans (mul_le_mul_of_nonneg_left haction (by norm_num))

end DifferentialGeometry.RicciFlow.Perelman
