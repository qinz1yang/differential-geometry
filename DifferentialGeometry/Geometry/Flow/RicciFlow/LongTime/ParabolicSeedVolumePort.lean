module

public import DifferentialGeometry.Geometry.Comparison.Volume.InteriorBallLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Metric.PullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionCompatibleFlows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ReducedAction
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Topology.LocallyConstant.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Metric.Noncollapsing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBackwardStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryHorizonExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryExtendAt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionVolumePort
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicSeedRicciPort
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicSeedRicciPort

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hasSmallParabolicCurvature.tracedRegion
    {H : EventData.ObservedHistory.{u}} {t : Icc (0 : ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {r : ℝ}
    (h : hasSmallParabolicCurvature H t p r) :
    H.isTracedRegion t p r (r ^ 2) (r ^ 2)⁻¹ := by
  obtain ⟨hr, a, hat, ha, htrace⟩ := h
  have hsqrt : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  have hscaled : 0 < Real.sqrt 3 * r :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) hr
  have hrr : r ≤ Real.sqrt 3 * r := le_mul_of_one_le_left hr.le hsqrt
  refine ⟨hr, sq_pos_of_pos hr, a, hat, ha, ?_⟩
  intro x hx
  obtain ⟨A, hA⟩ := htrace x hx
  have hbound := (A.isRmControlled_iff_isRmBoundedBy hscaled).mp hA
  refine ⟨A, hbound.mono (by positivity) ?_⟩
  exact (inv_le_inv₀ (sq_pos_of_pos hscaled) (sq_pos_of_pos hr)).mpr
    (pow_le_pow_left₀ hr.le hrr 2)

theorem hasSmallParabolicCurvature.volume_lower_of_nearby_center
    {H : EventData.ObservedHistory.{u}} {t : Icc (0 : ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {r w : ℝ}
    (hseed : hasSmallParabolicCurvature H t p r)
    (hvolume : ENNReal.ofReal (w * r ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r)
    {y : (H.stageAt t).Carrier}
    (hy : y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (r / 4))
    {s : ℝ} (hs : 0 < s) (hsr : s ≤ r / 2) :
    ENNReal.ofReal ((w * Real.exp (-3) / 512) * s ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) y s := by
  have hr : 0 < r := hseed.1
  obtain ⟨_, _, a, hat, _, htraces⟩ := hseed.tracedRegion
  have hsec : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r,
      SectionalBoundedBelowAt (H.stageMetric (H.activeStage t) t) x (-(r ^ 2)⁻¹) := by
    intro x hx
    obtain ⟨A, hA⟩ := htraces x hx
    have hbound := hA.1 t hat le_rfl
    rw [A.endpoint_eq] at hbound
    have hsectional := DifferentialGeometry.Geometry.Metric.sectionalBoundedBelowAt_neg_sqrt_of_normSq0S_le
      (H.stageMetric (H.activeStage t) t) x hbound
    simpa only [Real.sqrt_sq (inv_nonneg.mpr (sq_nonneg r))] using hsectional
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hvolume' := Volume.riemannianBallOf_volume_lower_of_nearby_center
    (H.stageMetric (H.activeStage t) t) (RiemannianMetricComplete.of_compact _)
    p y hr hs hsr hy hsec (by simpa only [hdim, DifferentialGeometry.Geometry.Measure.ballVolume] using hvolume)
  norm_num only [hdim, Nat.reduceSub, Nat.cast_ofNat] at hvolume'
  exact hvolume'

theorem hasSmallParabolicCurvature.volume_lower_along_nearby_trace
    {H : EventData.ObservedHistory.{u}} {t : Icc (0 : ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {r w : ℝ}
    (hseed : hasSmallParabolicCurvature H t p r)
    (hvolume : ENNReal.ofReal (w * r ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r)
    {y : (H.stageAt t).Carrier}
    (hy : y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (r / 4))
    (v : Icc (0 : ℝ) H.horizon) (hvt : v ≤ t)
    (hv : (t : ℝ) - r ^ 2 ≤ (v : ℝ)) :
    Nonempty (BackwardPointTrace H (H.activeStage v) (H.activeStage t)
      (H.activeStage_mono hvt) y) ∧
    ∀ A : BackwardPointTrace H (H.activeStage v) (H.activeStage t)
        (H.activeStage_mono hvt) y,
      ∀ s : ℝ, 0 < s → s ≤ r / 2 →
        ENNReal.ofReal ((w * Real.exp (-57) / 512) * s ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) le_rfl (H.activeStage_mono hvt)) s := by
  have hr : 0 < r := hseed.1
  have hbuffer : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p y +
      ENNReal.ofReal (r / 2) ≤ ENNReal.ofReal r := by
    calc
      _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 2) :=
        add_le_add hy.le le_rfl
      _ = ENNReal.ofReal (r / 4 + r / 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  have htraced := hseed.tracedRegion.recenter (half_pos hr) hbuffer
  have hycenter : y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) y (r / 2) := by
    change riemannianEDistOf _ y y < ENNReal.ofReal (r / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (half_pos hr)
  have htrace : Nonempty (BackwardPointTrace H (H.activeStage v) (H.activeStage t)
      (H.activeStage_mono hvt) y) := by
    obtain ⟨_, _, a, hat, ha, htraces⟩ := htraced
    have hav : a ≤ v := by
      change (a : ℝ) ≤ (v : ℝ)
      rw [ha]
      exact hv
    obtain ⟨A, _⟩ := htraces y hycenter
    exact ⟨A.restrictFirst (H.activeStage_mono hav) (H.activeStage_mono hvt)⟩
  refine ⟨htrace, ?_⟩
  intro A s hs hsr
  let κ : ℝ := w * Real.exp (-3) / 512
  have hterminal : ∀ d : ℝ, 0 < d → d ≤ r / 2 →
      ENNReal.ofReal κ * ENNReal.ofReal d ^ 3 ≤
        DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) y d := by
    intro d hd hdr
    have h := hseed.volume_lower_of_nearby_center hvolume hy hd hdr
    simpa only [κ, ENNReal.ofReal_mul' (pow_nonneg hd.le 3),
      ENNReal.ofReal_pow hd.le] using h
  have hearlier := H.volume_ball_ge_along_trace_of_isTracedRegion t v hvt y
    (inv_nonneg.mpr (sq_nonneg r)) htraced hv A (le_refl (r / 2)) hterminal hs hsr
  have hcancel : -54 * (r ^ 2)⁻¹ * r ^ 2 = (-54 : ℝ) := by
    field_simp [(sq_pos_of_pos hr).ne']
  rw [hcancel] at hearlier
  have hcoefficient : Real.exp (-54) * κ = w * Real.exp (-57) / 512 := by
    have hexp : Real.exp (-54) * Real.exp (-3) = Real.exp (-57) := by
      rw [← Real.exp_add]
      norm_num
    calc
      Real.exp (-54) * κ = w * (Real.exp (-54) * Real.exp (-3)) / 512 := by
        dsimp only [κ]
        ring
      _ = w * Real.exp (-57) / 512 := by rw [hexp]
  rw [hcoefficient] at hearlier
  simpa only [DifferentialGeometry.Geometry.Measure.ballVolume, ENNReal.ofReal_mul' (pow_nonneg hs.le 3),
    ENNReal.ofReal_pow hs.le] using hearlier

end DifferentialGeometry.RicciFlow.LongTime

end

section ParabolicSeed

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (exists_past_seed_core_traces_of_metric_distortion)

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem hasSmallParabolicCurvature.earlier_seed_on_half_depth
    {H : EventData.ObservedHistory.{u}} {T aSeed : Icc (0 : ℝ) H.horizon}
    (haT : aSeed ≤ T) (p : (H.stageAt T).Carrier) (r A : ℝ)
    (htime : 2 * r ^ 2 < (T : ℝ))
    (hclock : (aSeed : ℝ) = (T : ℝ) - r ^ 2)
    (hseed : hasSmallParabolicCurvature H T p r)
    (hvolume : ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume
        (H.stageMetric (H.activeStage T) T) p r)
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvT : v ≤ T)
    (hv : (T : ℝ) - r ^ 2 / 2 ≤ (v : ℝ)) :
    let O := seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
      (H.activeStage_mono hvT)
    let R := r / 100
    hasSmallParabolicCurvature H v O R ∧
      ENNReal.ofReal ((A⁻¹ * Real.exp (-57) / 512) * R ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume
          (H.stageMetric (H.activeStage v) v) O R ∧
      2 * R ^ 2 < (v : ℝ) := by
  classical
  intro O R
  have hr : 0 < r := hseed.1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hsqrt : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  have hrr : r ≤ Real.sqrt 3 * r := le_mul_of_one_le_left hr.le hsqrt
  have hball : H.isParabolicallyRmControlledBall T p r := by
    obtain ⟨_hr, a, hat, ha, htraces⟩ := hseed
    refine ⟨hr, a, hat, ha, ?_⟩
    intro x hx
    obtain ⟨A, hA⟩ := htraces x hx
    have hpow : r ^ 4 ≤ (Real.sqrt 3 * r) ^ 4 := pow_le_pow_left₀ hr.le hrr 4
    refine ⟨A, ?_, ?_⟩
    · intro u hau hut
      exact (mul_le_mul_of_nonneg_right hpow (normSq0S_nonneg _ _ _ _)).trans
        (hA.1 u hau hut)
    · intro i hi hl
      exact (mul_le_mul_of_nonneg_right hpow (normSq0S_nonneg _ _ _ _)).trans
        (hA.2 i hi hl)
  let clock : ℝ := Real.sqrt ((T : ℝ) - v)
  have hclockNonneg : 0 ≤ clock := Real.sqrt_nonneg _
  have hclockSq : clock ^ 2 = (T : ℝ) - v := Real.sq_sqrt (sub_nonneg.mpr hvT)
  have hclockLe : clock ≤ r := (sq_le_sq₀ hclockNonneg hr.le).mp (by
    rw [hclockSq]
    nlinarith [sq_nonneg r])
  have hclockEq : (v : ℝ) = (T : ℝ) - clock ^ 2 := by rw [hclockSq]; ring
  have hratio : clock ^ 2 / r ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    rw [hclockSq]
    linarith
  have hdistortion : Real.exp (2 * (3 / r ^ 2) * clock ^ 2) ≤ (10 : ℝ) ^ 2 := by
    have hcoef : 2 * (3 / r ^ 2) * clock ^ 2 ≤ 3 := by
      calc
        _ = 6 * (clock ^ 2 / r ^ 2) := by ring
        _ ≤ 6 * (1 / 2) := mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ = 3 := by norm_num
    have heq : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = (1 + 1) + 1 by norm_num, Real.exp_add, Real.exp_add]
      ring
    have he2 : (Real.exp 1) ^ 2 < 9 := by
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    have he3 : (Real.exp 1) ^ 3 < 27 := by
      have hmul := mul_lt_mul_of_pos_right he2 (Real.exp_pos 1)
      have hnine := mul_lt_mul_of_pos_left Real.exp_one_lt_three (by norm_num : (0 : ℝ) < 9)
      nlinarith only [hmul, hnine]
    refine le_of_lt ?_
    calc
      _ ≤ Real.exp 3 := Real.exp_le_exp.mpr hcoef
      _ < 27 := by rwa [heq]
      _ ≤ (10 : ℝ) ^ 2 := by norm_num
  have hmargin : R < (3 * r / 4) / (10 : ℝ) := by dsimp only [R]; linarith
  obtain ⟨b0, hb0v, hb0, htraces⟩ :=
    EventData.ObservedHistory.exists_past_seed_core_traces_of_metric_distortion H T v hvT p r clock
      hball hclockNonneg hclockLe hclockEq
      (seedTrace.restrictFirst (H.activeStage_mono hav) (H.activeStage_mono hvT))
      R 10 (by norm_num) hdistortion hmargin
  have hb0a : b0 = aSeed := Subtype.ext (hb0.trans hclock.symm)
  subst b0
  have hstart : (aSeed : ℝ) ≤ (v : ℝ) - R ^ 2 := by
    rw [hclock]
    dsimp only [R]
    nlinarith [sq_nonneg r]
  let b : Icc (0 : ℝ) H.horizon :=
    ⟨(v : ℝ) - R ^ 2, aSeed.property.1.trans hstart,
      (sub_le_self _ (sq_nonneg R)).trans v.property.2⟩
  have hab : aSeed ≤ b := hstart
  have hbv : b ≤ v := sub_le_self _ (sq_nonneg R)
  have hstrongScale : Real.sqrt 3 * R ≤ r := by
    have hsqrtLe : Real.sqrt 3 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
    dsimp only [R]
    nlinarith [mul_le_mul_of_nonneg_right hsqrtLe hr.le]
  have hsmall : hasSmallParabolicCurvature H v O R := by
    refine ⟨hR, b, hbv, rfl, ?_⟩
    intro y hy
    have hO :
        (seedTrace.restrictFirst (H.activeStage_mono hav) (H.activeStage_mono hvT)).point
          (H.activeStage v) le_rfl (H.activeStage_mono hvT) = O := rfl
    have hphysical : riemannianEDistOf
        (H.stageMetric (H.activeStage v) ((T : ℝ) - clock ^ 2))
        ((seedTrace.restrictFirst (H.activeStage_mono hav) (H.activeStage_mono hvT)).point
          (H.activeStage v) le_rfl (H.activeStage_mono hvT)) y < ENNReal.ofReal R := by
      rw [← hclockEq, hO]
      exact hy
    obtain ⟨A, hA⟩ := htraces y hphysical
    exact ⟨A.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbv),
      hA.restrictFirst A (by positivity) hstrongScale hab hbv⟩
  refine ⟨hsmall, ?_, ?_⟩
  · have hp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage T) T) p (r / 4) := by
      change riemannianEDistOf _ p p < ENNReal.ofReal (r / 4)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hvStart : (T : ℝ) - r ^ 2 ≤ (v : ℝ) := by rw [← hclock]; exact hav
    have hvol := (hseed.volume_lower_along_nearby_trace hvolume hp v hvT hvStart).2
      (seedTrace.restrictFirst (H.activeStage_mono hav) (H.activeStage_mono hvT))
      R hR (by dsimp only [R]; linarith)
    exact hvol
  · dsimp only [R]
    nlinarith [sq_nonneg r]

end DifferentialGeometry.RicciFlow.LongTime
end

end ParabolicSeed
