module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Span
public import DifferentialGeometry.Geometry.Comparison.Volume.Family.EarlySlabVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Predicates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FlowBall.Functional
public import DifferentialGeometry.Analysis.Sobolev.Energy
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.Regular
public import DifferentialGeometry.Geometry.Metric.VolumeComparison.DyadicSelection
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.Comparison.Volume.CompactFamily
public import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Tangent
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

@[expose] public section

set_option autoImplicit false

section ScalarCutoff

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature


namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open _root_.Bundle DifferentialGeometry.Tensor0SBundle Set
open scoped _root_.Manifold ContDiff ENNReal

open DifferentialGeometry.Integral.Measure

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

namespace FlowMetricBall

variable {S : SolutionOn (I := I) (M := M) D}
variable {time : RealTimeInterval.FlowTime D}

omit [SigmaCompactSpace M] [T2Space M] in
theorem scalarControlled_of_radius_le
    (B B' : FlowMetricBall S time) (hc : B'.center = B.center)
    (hr : B'.radius ≤ B.radius) (hB : B.IsScalarControlled) :
    B'.IsScalarControlled := by
  intro x hx
  have hxB : x ∈ B.set := by
    change DifferentialGeometry.riemannianEDistOf (I := I)
      (S.base.metric (time : ℝ)) B'.center x < ENNReal.ofReal B'.radius at hx
    change DifferentialGeometry.riemannianEDistOf (I := I)
      (S.base.metric (time : ℝ)) B.center x < ENNReal.ofReal B.radius
    rw [hc] at hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal hr)
  have hs := hB x hxB
  by_cases hR : 0 ≤ S.scalar (time : ℝ) x
  · exact (mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ B'.radius_pos.le B.radius_pos.le).2 hr) hR).trans hs
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg B'.radius)
      (le_of_not_ge hR)).trans zero_le_one

theorem exists_scalar_coll_scale
    [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless]
    [T2Space (TangentBundle I M)] [T3Space M] [ConnectedSpace M]
    [CompactSpace M]
    (B : FlowMetricBall S time) (hB : B.IsScalarControlled) :
    ∃ B' : FlowMetricBall S time,
      B'.Nested B ∧ B'.radius ≤ B.radius ∧ B'.IsScalarControlled ∧
      B'.volume.toReal / B'.radius ^ Module.finrank ℝ E ≤
        B.volume.toReal / B.radius ^ Module.finrank ℝ E ∧
      B'.volume.toReal < (2 : ℝ) ^ (Module.finrank ℝ E + 1) *
        (volumeMeasureOn (I := I) (M := M) S.family time
          {x : M | DifferentialGeometry.riemannianEDistOf
            (I := I) (S.base.metric (time : ℝ)) B'.center x <
              ENNReal.ofReal (B'.radius / 2)}).toReal := by
  let n : ℕ := Module.finrank ℝ E
  let g : SmoothRiemannianMetric I M := S.base.metric (time : ℝ)
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let mu : MeasureTheory.Measure M := volumeMeasureOn (I := I) (M := M) S.family time
  let p : M := B.center
  let r : ℝ := B.radius
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun y : M => TangentSpace I y) x
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := fun x =>
    Bundle.instInnerProductSpaceReal (E := fun y : M => TangentSpace I y) x
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := inferInstance
  have hball : ∀ s : ℝ, Metric.eball p (ENNReal.ofReal s) =
      {x : M | riemannianEDistOf g p x < ENNReal.ofReal s} := by
    intro s
    ext x
    simp only [Metric.mem_eball]
    change Manifold.riemannianEDist I x p < ENNReal.ofReal s ↔
      Manifold.riemannianEDist I p x < ENNReal.ofReal s
    rw [Manifold.riemannianEDist_comm]
  have : MeasureTheory.IsFiniteMeasure mu :=
    DifferentialGeometry.Integral.Measure.volumeMeasureOn_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) S.family time
  obtain ⟨ε, ρ, hε, hρ, hvol⟩ :=
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.exists_edist_vol
      (I := I) (g := g) p
  have hr : 0 < r := by simpa only [r] using B.radius_pos
  have ha_tend : Filter.Tendsto (fun j : ℕ => r / (2 : ℝ) ^ j) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) := by
      simpa only [one_div] using
        tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [div_eq_mul_inv, inv_pow, mul_comm, mul_zero] using hpow.mul_const r
  have ha_small : ∀ᶠ j : ℕ in Filter.atTop, r / (2 : ℝ) ^ j ≤ ρ := by
    filter_upwards [ha_tend.eventually_lt_const hρ] with j hj
    exact hj.le
  have hlowW : ∀ᶠ j : ℕ in Filter.atTop,
      ε * (r / (2 : ℝ) ^ j) ^ n ≤
        (mu (Metric.eball p (ENNReal.ofReal (r / (2 : ℝ) ^ j)))).toReal := by
    filter_upwards [ha_small] with j hj
    have hjpos : 0 < r / (2 : ℝ) ^ j := div_pos hr (pow_pos (by norm_num) j)
    have h := hvol (r / (2 : ℝ) ^ j) hjpos hj
    rw [hball]
    simpa only [n, g, mu, p, volumeMeasureOn_eq_metric, SolutionOn.family_metric] using h
  obtain ⟨j, hjbase, hjdrop⟩ :=
    DifferentialGeometry.Geometry.exists_dyadic_subball_volume_drop
      mu p hr hε n (MeasureTheory.measure_ne_top mu (Metric.eball p (ENNReal.ofReal r))) hlowW
  have hrad : ∀ k : ℕ, (B.dyadic k).radius = r / (2 : ℝ) ^ k := by
    intro k
    simp only [dyadic_radius, r, div_eq_mul_inv, one_mul, inv_pow, mul_comm]
  have hvol : ∀ k : ℕ, (B.dyadic k).volume =
      mu (Metric.eball p (ENNReal.ofReal (r / (2 : ℝ) ^ k))) := by
    intro k
    simp only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt, mu,
      dyadic, shrink, p, g, hball, r, div_eq_mul_inv, one_mul, inv_pow, mul_comm]
  have hvolB : B.volume = mu (Metric.eball p (ENNReal.ofReal r)) := by
    simp only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt, mu,
      p, g, hball, r]
  have hjbase' : (B.dyadic j).volume.toReal / (B.dyadic j).radius ^ n ≤
      B.volume.toReal / B.radius ^ n := by
    rw [hvol j, hvolB, hrad j]
    simpa only [n, r] using hjbase
  have hjdrop' : (B.dyadic j).volume.toReal <
      (2 : ℝ) ^ (n + 1) * (B.dyadic (j + 1)).volume.toReal := by
    rw [hvol j, hvol (j + 1)]
    simpa only [n, hrad j, hrad (j + 1), pow_succ, div_div] using hjdrop
  refine ⟨B.dyadic j, ?_, ?_, ?_, ?_, ?_⟩
  · apply shrink_nested B (by positivity)
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · rw [dyadic_radius]
    exact mul_le_of_le_one_left B.radius_pos.le
      (pow_le_one₀ (by norm_num) (by norm_num))
  · apply scalarControlled_of_radius_le B (B.dyadic j) rfl _ hB
    rw [dyadic_radius]
    exact mul_le_of_le_one_left B.radius_pos.le
      (pow_le_one₀ (by norm_num) (by norm_num))
  · exact hjbase'
  · rw [show (B.dyadic j).radius / 2 = r / (2 : ℝ) ^ (j + 1) by
      rw [hrad j]
      field_simp
      ring]
    change (B.dyadic j).volume.toReal <
      (2 : ℝ) ^ (n + 1) *
        (volumeMeasureOn (I := I) (M := M) S.family time
          {x : M | riemannianEDistOf g p x <
            ENNReal.ofReal (r / (2 : ℝ) ^ (j + 1))}).toReal
    rw [← hball (r / (2 : ℝ) ^ (j + 1))]
    rw [← hvol (j + 1)]
    exact hjdrop'

end FlowMetricBall

end

end DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open _root_.Bundle DifferentialGeometry.Tensor0SBundle MeasureTheory Set Function
open scoped _root_.Manifold ContDiff ENNReal
open DifferentialGeometry.RicciFlow.Entropy

open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

local instance instMeasurableSpaceScalarCutoff : MeasurableSpace M := borel M
local instance instBorelSpaceScalarCutoff : BorelSpace M := ⟨rfl⟩

private theorem scale_scalar_eq {r : ℝ} (hr : 0 < r) :
    r ^ 2 * (1 / r ^ 2) = 1 := by
  field_simp [hr.ne']

theorem flowball_wform_of_scalar_controlled
    {S : SolutionOn (I := I) (M := M) D}
    {time : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.FlowTime D}
    (B : FlowMetricBall S time) (hB : B.IsScalarControlled) (C : ℝ) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧ support v ⊆ B.set ∧
      (∫ x, v x ^ 2
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          I M (S.base.metric time))) = 1 ∧
      Integrable (fun x => (S.base.metric time).inner x
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := I) (S.base.metric time) v x)
        (DifferentialGeometry.Geometry.Operator.gradFun
          (I := I) (S.base.metric time) v x))
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          I M (S.base.metric time)) ∧
      (∫ x, 4 * B.radius ^ 2 *
            (S.base.metric time).inner x
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := I) (S.base.metric time) v x)
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := I) (S.base.metric time) v x) +
          B.radius ^ 2 *
            DifferentialGeometry.Geometry.Curvature.metricScalarAt
              (I := I) (M := M) (S.base.metric time) x * v x ^ 2 -
          v x ^ 2 * Real.log (v x ^ 2) + C * v x ^ 2
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          I M (S.base.metric time))) ≤
        4 * B.radius ^ 2 *
            ((ENNReal.ofReal (5 / B.radius) * B.volume ^ (1 / 2 : ℝ)).toReal /
              (((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                  I M (S.base.metric time)
                  {x | DifferentialGeometry.riemannianEDistOf
                    (I := I) (S.base.metric time) B.center x <
                      ENNReal.ofReal (B.radius / 2)}) ^
                    (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
          B.radius ^ 2 *
            (1 / B.radius ^ 2) +
          Real.log B.volume.toReal + C := by
  let R : M → ℝ := fun x =>
    DifferentialGeometry.Geometry.Curvature.metricScalarAt
      (I := I) (M := M) (S.base.metric time) x
  have hRcont : Continuous R := by
    simpa only [R] using
      (DifferentialGeometry.Geometry.Curvature.metricScalar_smooth
        (I := I) (M := M) (S.base.metric time)).continuous
  have hR : ∀ x, x ∈ B.set →
      R x ≤ 1 / B.radius ^ 2 := by
    intro x hx
    have hs := hB x hx
    change B.radius ^ 2 * R x ≤ 1 at hs
    exact (le_div_iff₀ (sq_pos_of_pos B.radius_pos)).2 (by nlinarith)
  have hw := DifferentialGeometry.Analysis.Sobolev.exists_cutoff_wform
    (I := I) (M := M) (S.base.metric time) B.center B.radius_pos
    (R := R) hRcont (tau := B.radius ^ 2)
    (K := 1 / B.radius ^ 2)
    (C := C) (sq_nonneg B.radius)
    (fun x hx => hR x hx)
  simpa only [R, FlowMetricBall.set, FlowMetricBall.setAt,
    FlowMetricBall.volume,
    DifferentialGeometry.Integral.Measure.volumeMeasureOn_eq_metric,
    SolutionOn.family_metric] using hw

theorem flowball_w_upper_of_scalar_controlled
    {S : SolutionOn (I := I) (M := M) D}
    {time : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.FlowTime D}
    (B : FlowMetricBall S time) (hB : B.IsScalarControlled)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ w ∧ (∀ x : M, 0 < w x) ∧
      (∫ x, w x ^ 2
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          I M (S.base.metric time))) = 1 ∧
      wFunctional
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            I M (S.base.metric time))
          (Module.finrank ℝ E) (B.radius ^ 2)
          (fun x => DifferentialGeometry.Geometry.Curvature.metricScalarAt
            (I := I) (M := M) (S.base.metric time) x)
          (fun x => (S.base.metric time).inner x
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential (Module.finrank ℝ E) (B.radius ^ 2)
                (fun y => w y * w y)) x)
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential (Module.finrank ℝ E) (B.radius ^ 2)
                (fun y => w y * w y)) x))
          (perelmanPotential (Module.finrank ℝ E) (B.radius ^ 2)
            (fun y => w y * w y)) ≤
        4 * B.radius ^ 2 *
            ((ENNReal.ofReal (5 / B.radius) * B.volume ^ (1 / 2 : ℝ)).toReal /
              (((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                  I M (S.base.metric time)
                  {x | DifferentialGeometry.riemannianEDistOf
                    (I := I) (S.base.metric time) B.center x <
                      ENNReal.ofReal (B.radius / 2)}) ^
                    (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
          B.radius ^ 2 *
            (1 / B.radius ^ 2) +
          Real.log B.volume.toReal +
          (Real.log (perelmanDensityPrefactor
            (Module.finrank ℝ E) (B.radius ^ 2)) - (Module.finrank ℝ E : ℝ)) + δ := by
  let : Nonempty M := ⟨B.center⟩
  let g : SmoothRiemannianMetric I M := S.base.metric time
  let μ := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g
  let n : ℕ := Module.finrank ℝ E
  let tau : ℝ := B.radius ^ 2
  let R : M → ℝ := fun x =>
    DifferentialGeometry.Geometry.Curvature.metricScalarAt
      (I := I) (M := M) g x
  let C₀ : ℝ := Real.log (perelmanDensityPrefactor n tau) - (n : ℝ)
  have htau : 0 < tau := by
    dsimp only [tau]
    exact sq_pos_of_pos B.radius_pos
  have hRcont : Continuous R := by
    simpa only [R] using
      (DifferentialGeometry.Geometry.Curvature.metricScalar_smooth
        (I := I) (M := M) g).continuous
  obtain ⟨v, hv, _hvsupp, hvmass, hvgradi, hvupper⟩ :=
    flowball_wform_of_scalar_controlled (I := I) (M := M) B hB C₀
  have hvgradi' : Integrable (fun x => g.inner x
      (gradientFun (I := I) g v x) (gradientFun (I := I) g v x)) μ := by
    simpa only [g, μ, gradient_eq_gradFun] using hvgradi
  have hvmass' : (∫ x, v x ^ 2 ∂μ) = 1 := by
    simpa only [g, μ] using hvmass
  obtain ⟨w, hw, hwpos, hwmass, hwapprox⟩ :=
    exists_pos_wform (I := I) (M := M) g hv hvmass' hvgradi'
      hRcont (tau := tau) (C := C₀) (δ := δ) htau.le hδ
  refine ⟨w, hw, hwpos, ?_, ?_⟩
  · simpa only [g, μ] using hwmass
  · have hvsquare :
        (∫ x, 4 * tau * g.inner x
              (gradientFun (I := I) g v x) (gradientFun (I := I) g v x) +
            tau * R x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2) + C₀ * v x ^ 2
          ∂μ) ≤
          4 * B.radius ^ 2 *
              ((ENNReal.ofReal (5 / B.radius) * B.volume ^ (1 / 2 : ℝ)).toReal /
                (((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                    I M (S.base.metric time)
                    {x | DifferentialGeometry.riemannianEDistOf
                      (I := I) (S.base.metric time) B.center x <
                        ENNReal.ofReal (B.radius / 2)}) ^
                      (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
            B.radius ^ 2 *
              (1 / B.radius ^ 2) +
            Real.log B.volume.toReal + C₀ := by
      simpa only [g, μ, tau, R, gradient_eq_gradFun] using hvupper
    rw [w_square_form μ g n htau R hw hwpos]
    calc
      (∫ x, 4 * tau * g.inner x
            (gradientFun (I := I) g w x) (gradientFun (I := I) g w x) +
          tau * R x * (w x * w x) - (w x * w x) * Real.log (w x * w x) +
          (Real.log (perelmanDensityPrefactor n tau) - (n : ℝ)) * (w x * w x) ∂μ) ≤
          (∫ x, 4 * tau * g.inner x
                (gradientFun (I := I) g v x) (gradientFun (I := I) g v x) +
              tau * R x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2) + C₀ * v x ^ 2
            ∂μ) + δ := by
        simpa only [pow_two, C₀] using hwapprox
      _ ≤ (4 * B.radius ^ 2 *
              ((ENNReal.ofReal (5 / B.radius) * B.volume ^ (1 / 2 : ℝ)).toReal /
                (((DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                    I M (S.base.metric time)
                    {x | DifferentialGeometry.riemannianEDistOf
                      (I := I) (S.base.metric time) B.center x <
                        ENNReal.ofReal (B.radius / 2)}) ^
                      (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
            B.radius ^ 2 *
              (1 / B.radius ^ 2) +
            Real.log B.volume.toReal + C₀) + δ :=
        by linarith
      _ = _ := by rfl

def scalarCollapseWConst (n : ℕ) : ℝ :=
  400 * (2 : ℝ) ^ (n + 1) + (1 : ℝ) +
    (-(n : ℝ) / 2) * Real.log (4 * Real.pi) - (n : ℝ)

theorem exists_scalar_controlled_w_bound
    [CompleteSpace E] [T2Space (TangentBundle I M)] [T3Space M]
    [ConnectedSpace M]
    {S : SolutionOn (I := I) (M := M) D}
    {time : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.FlowTime D}
    (B : FlowMetricBall S time) (hB : B.IsScalarControlled)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (B' : FlowMetricBall S time) (w : M → ℝ),
      B'.Nested B ∧ B'.radius ≤ B.radius ∧ B'.IsScalarControlled ∧
      B'.volume.toReal / B'.radius ^ Module.finrank ℝ E ≤
        B.volume.toReal / B.radius ^ Module.finrank ℝ E ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ w ∧ (∀ x : M, 0 < w x) ∧
      (∫ x, w x ^ 2
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          I M (S.base.metric time))) = 1 ∧
      wFunctional
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            I M (S.base.metric time))
          (Module.finrank ℝ E) (B'.radius ^ 2)
          (fun x => DifferentialGeometry.Geometry.Curvature.metricScalarAt
            (I := I) (M := M) (S.base.metric time) x)
          (fun x => (S.base.metric time).inner x
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential (Module.finrank ℝ E) (B'.radius ^ 2)
                (fun y => w y * w y)) x)
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential (Module.finrank ℝ E) (B'.radius ^ 2)
                (fun y => w y * w y)) x))
          (perelmanPotential (Module.finrank ℝ E) (B'.radius ^ 2)
            (fun y => w y * w y)) ≤
        scalarCollapseWConst (Module.finrank ℝ E) +
          Real.log (B.volume.toReal / B.radius ^ Module.finrank ℝ E) + δ := by
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨B', hnest, hrle, hB', hnorm, hdouble⟩ :=
    FlowMetricBall.exists_scalar_coll_scale (I := I) (M := M) (S := S) (time := time) B hB
  obtain ⟨w, hw, hwpos, hwmass, hwupper⟩ :=
    flowball_w_upper_of_scalar_controlled (I := I) (M := M) B' hB' hδ
  let H : ℝ≥0∞ :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      I M (S.base.metric time)
      {x : M | DifferentialGeometry.riemannianEDistOf
        (I := I) (S.base.metric time) B'.center x < ENNReal.ofReal (B'.radius / 2)}
  have hHr : 0 < H.toReal := by
    simpa only [H] using edist_vol_pos (I := I) (M := M)
      (S.base.metric time) B'.center (half_pos B'.radius_pos)
  have hgrad :
      4 * B'.radius ^ 2 *
          ((ENNReal.ofReal (5 / B'.radius) * B'.volume ^ (1 / 2 : ℝ)).toReal /
            ((H ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2 ≤
        400 * (2 : ℝ) ^ (n + 1) := by
    exact cutoff_gradient_energy_le B'.radius_pos hHr (by
      simpa only [n, H,
        DifferentialGeometry.Integral.Measure.volumeMeasureOn_eq_metric,
        SolutionOn.family_metric] using hdouble)
  have hcurv := scale_scalar_eq B'.radius_pos
  have hB'vol : 0 < B'.volume.toReal := by
    simpa only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
      DifferentialGeometry.Integral.Measure.volumeMeasureOn_eq_metric,
      SolutionOn.family_metric] using
        edist_vol_pos (I := I) (M := M) (S.base.metric time) B'.center B'.radius_pos
  have hBvol : 0 < B.volume.toReal := by
    simpa only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
      DifferentialGeometry.Integral.Measure.volumeMeasureOn_eq_metric,
      SolutionOn.family_metric] using
        edist_vol_pos (I := I) (M := M) (S.base.metric time) B.center B.radius_pos
  have hnorm' : 0 < B'.volume.toReal / B'.radius ^ n :=
    div_pos hB'vol (pow_pos B'.radius_pos n)
  have hlog : Real.log (B'.volume.toReal / B'.radius ^ n) ≤
      Real.log (B.volume.toReal / B.radius ^ n) := by
    exact Real.log_le_log hnorm' (by simpa only [n] using hnorm)
  have hscale := log_mul_perelmanDensityPrefactor_eq n B'.radius_pos hB'vol
  refine ⟨B', w, hnest, hrle, hB', hnorm, hw, hwpos, hwmass, ?_⟩
  calc
    wFunctional
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            I M (S.base.metric time)) n (B'.radius ^ 2)
          (fun x => DifferentialGeometry.Geometry.Curvature.metricScalarAt
            (I := I) (M := M) (S.base.metric time) x)
          (fun x => (S.base.metric time).inner x
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential n (B'.radius ^ 2) (fun y => w y * w y)) x)
            (gradientFun (I := I) (S.base.metric time)
              (perelmanPotential n (B'.radius ^ 2) (fun y => w y * w y)) x))
          (perelmanPotential n (B'.radius ^ 2) (fun y => w y * w y))
        ≤ 4 * B'.radius ^ 2 *
              ((ENNReal.ofReal (5 / B'.radius) * B'.volume ^ (1 / 2 : ℝ)).toReal /
                ((H ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
            B'.radius ^ 2 * (1 / B'.radius ^ 2) +
            Real.log B'.volume.toReal +
            (Real.log (perelmanDensityPrefactor n (B'.radius ^ 2)) - (n : ℝ)) + δ := by
          simpa only [n, H] using hwupper
    _ ≤ 400 * (2 : ℝ) ^ (n + 1) + (1 : ℝ) +
          Real.log (B'.volume.toReal / B'.radius ^ n) +
          (-(n : ℝ) / 2) * Real.log (4 * Real.pi) - (n : ℝ) + δ := by
        rw [hcurv]
        calc
          4 * B'.radius ^ 2 *
                ((ENNReal.ofReal (5 / B'.radius) * B'.volume ^ (1 / 2 : ℝ)).toReal /
                  ((H ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
              (1 : ℝ) + Real.log B'.volume.toReal +
              (Real.log (perelmanDensityPrefactor n (B'.radius ^ 2)) - (n : ℝ)) + δ =
            4 * B'.radius ^ 2 *
                ((ENNReal.ofReal (5 / B'.radius) * B'.volume ^ (1 / 2 : ℝ)).toReal /
                  ((H ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
              (1 : ℝ) +
              (Real.log (B'.volume.toReal / B'.radius ^ n) +
                (-(n : ℝ) / 2) * Real.log (4 * Real.pi) - (n : ℝ)) + δ := by
                  linarith
          _ ≤ 400 * (2 : ℝ) ^ (n + 1) + (1 : ℝ) +
                Real.log (B'.volume.toReal / B'.radius ^ n) +
                (-(n : ℝ) / 2) * Real.log (4 * Real.pi) - (n : ℝ) + δ := by
                  linarith
    _ ≤ scalarCollapseWConst n +
          Real.log (B.volume.toReal / B.radius ^ n) + δ := by
        unfold scalarCollapseWConst
        linarith
    _ = scalarCollapseWConst (Module.finrank ℝ E) +
          Real.log (B.volume.toReal / B.radius ^ Module.finrank ℝ E) + δ := rfl

end

end DifferentialGeometry.RicciFlow.Perelman

end ScalarCutoff

section ScalarNoncollapse

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature


open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open _root_.Bundle MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Entropy

universe u uE uH

variable {M : Type u}
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M]
variable [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
theorem scalar_noncollapse_of_lowerW
    [T2Space (TangentBundle I M)]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {t : RealTimeInterval.FlowTime D}
    (B : FlowMetricBall S t) (hB : B.IsScalarControlled) {L : Real}
    (hW : ∀ {theta : Real}, 0 < theta → theta ≤ B.radius ^ 2 →
      ∀ {v : M → Real}, ContMDiff I 𝓘(Real) ∞ v → (∀ x : M, 0 < v x) →
        (∫ x, v x ∂(riemannianVolumeMeasure (I := I) (M := M)
          (S.family.metric (t : Real)))) = 1 →
        L ≤ flowW (I := I) (M := M) S (t : Real) theta v) :
    B.IsKappaNoncollapsed
      (Real.exp (L - scalarCollapseWConst (Module.finrank Real E) - 1)) := by
  let kappa : Real :=
    Real.exp (L - scalarCollapseWConst (Module.finrank Real E) - 1)
  have hkappa : 0 < kappa := by
    exact Real.exp_pos _
  refine ⟨hkappa, ?_⟩
  obtain ⟨B', w, _hnest, hB'radius, _hB'curv, _hnorm,
      hw, hwpos, hwmass, hwupper⟩ :=
    exists_scalar_controlled_w_bound (I := I) (M := M) B hB
      (δ := 1) (hδ := by norm_num)
  have hB'sq : B'.radius ^ 2 ≤ B.radius ^ 2 :=
    (sq_le_sq₀ B'.radius_pos.le B.radius_pos.le).2 hB'radius
  have htheta : 0 < B'.radius ^ 2 := sq_pos_of_pos B'.radius_pos
  have hwsq : ContMDiff I 𝓘(Real) ∞ (fun x : M => w x * w x) := by
    change ContMDiff I 𝓘(Real) ∞ (w * w)
    exact hw.mul hw
  have hwsq_pos : ∀ x : M, 0 < w x * w x := by
    intro x
    exact mul_pos (hwpos x) (hwpos x)
  have hwsq_mass :
      (∫ x, w x * w x
        ∂(riemannianVolumeMeasure (I := I) (M := M)
          (S.family.metric (t : Real)))) = 1 := by
    simpa only [pow_two, SolutionOn.family_metric] using hwmass
  have hwlower :
      L ≤ flowW (I := I) (M := M) S (t : Real) (B'.radius ^ 2)
        (fun x => w x * w x) :=
    hW htheta hB'sq hwsq hwsq_pos hwsq_mass
  have hwupper' :
      flowW (I := I) (M := M) S (t : Real) (B'.radius ^ 2)
          (fun x => w x * w x) ≤
        scalarCollapseWConst (Module.finrank Real E) +
          Real.log (B.volume.toReal /
            B.radius ^ Module.finrank Real E) + 1 := by
    have hscalar : S.base.scalar (t : Real) =
        fun x => metricScalarAt (I := I) (M := M) (S.base.metric (t : Real)) x := by
      funext x
      rfl
    simpa only [flowW, SolutionOn.family_metric (I := I) S,
      SolutionOn.scalar_eq S, hscalar] using hwupper
  have hlog :
      L - scalarCollapseWConst (Module.finrank Real E) - 1 ≤
        Real.log (B.volume.toReal / B.radius ^ Module.finrank Real E) := by
    linarith [hwlower.trans hwupper']
  have hBvol : 0 < B.volume.toReal := by
    simpa only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
      volumeMeasureOn_eq_metric, SolutionOn.family_metric] using
        edist_vol_pos (I := I) (M := M)
          (S.base.metric t) B.center B.radius_pos
  have hratio :
      0 < B.volume.toReal / B.radius ^ Module.finrank Real E :=
    div_pos hBvol (pow_pos B.radius_pos _)
  have hkappa_ratio :
      kappa ≤ B.volume.toReal / B.radius ^ Module.finrank Real E := by
    dsimp only [kappa]
    rw [← Real.exp_log hratio]
    exact Real.exp_le_exp.mpr hlog
  have hkappa_real :
      kappa * B.radius ^ Module.finrank Real E ≤ B.volume.toReal :=
    (le_div_iff₀ (pow_pos B.radius_pos _)).1 hkappa_ratio
  calc
    ENNReal.ofReal kappa *
          ENNReal.ofReal B.radius ^ Module.finrank Real E =
        ENNReal.ofReal
          (kappa * B.radius ^ Module.finrank Real E) := by
      rw [ENNReal.ofReal_mul hkappa.le,
        ENNReal.ofReal_pow B.radius_pos.le]
    _ ≤ ENNReal.ofReal B.volume.toReal :=
      ENNReal.ofReal_le_ofReal hkappa_real
    _ ≤ B.volume := ENNReal.ofReal_toReal_le

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [BoundarylessManifold I M] in
theorem early_slab_ball_lower
    [T2Space (TangentBundle I M)]
    {omega : Real} (h0omega : 0 < omega)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 omega h0omega))
    (hG : MetricFamilySmoothOn (I := I) (M := M)
      (RealTimeInterval.closedOpen 0 omega h0omega) S.family.metric)
    {rho : Real} (hrho : 0 < rho) :
    ∃ tau kappa : Real, 0 < tau ∧ tau < omega ∧ 0 < kappa ∧
      ∀ (t : RealTimeInterval.FlowTime (RealTimeInterval.closedOpen 0 omega h0omega)),
        (t : Real) ≤ tau → ∀ B : FlowMetricBall S t, B.radius ≤ rho →
          B.IsKappaNoncollapsed kappa := by
  obtain ⟨tau, kappa, htau, htauomega, hkappa, hvol⟩ :=
    family_early_slab_volume (I := I) h0omega S.family.metric hG hrho
  refine ⟨tau, kappa, htau, htauomega, hkappa, ?_⟩
  intro t ht B hBrho
  refine ⟨hkappa, ?_⟩
  simpa only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
    volumeMeasureOn_eq_metric, SolutionOn.family_metric] using
      hvol t ht B.center B.radius_pos hBrho

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
  [I.Boundaryless] [BoundarylessManifold I M] [CompactSpace M] in
private theorem noncollapsed_mono_constant
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {t : RealTimeInterval.FlowTime D} {B : FlowMetricBall S t}
    {kappa kappa' : Real} (hkappa : 0 < kappa) (hle : kappa ≤ kappa')
    (hB : B.IsKappaNoncollapsed kappa') : B.IsKappaNoncollapsed kappa := by
  exact ⟨hkappa, (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl).trans hB.2⟩

omit [BoundarylessManifold I M] in
theorem strongScalarNoLocalCollapsing_of_lowerW
    [T2Space (TangentBundle I M)]
    {omega : Real} (h0omega : 0 < omega)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 omega h0omega))
    (hG : MetricFamilySmoothOn (I := I) (M := M)
      (RealTimeInterval.closedOpen 0 omega h0omega) S.family.metric)
    {rho : Real} (hrho : 0 < rho)
    (hW : ∀ a : Real, 0 < a → ∃ L : Real,
      ∀ (t : RealTimeInterval.FlowTime (RealTimeInterval.closedOpen 0 omega h0omega)),
        a ≤ (t : Real) → ∀ {theta : Real}, 0 < theta → theta ≤ rho ^ 2 →
        ∀ {v : M → Real}, ContMDiff I 𝓘(Real) ∞ v → (∀ x : M, 0 < v x) →
          (∫ x, v x ∂(riemannianVolumeMeasure (I := I) (M := M)
            (S.family.metric (t : Real)))) = 1 →
          L ≤ flowW (I := I) (M := M) S (t : Real) theta v) :
    StrongScalarNoLocalCollapsing S rho := by
  obtain ⟨tau, kappa0, htau, _htauomega, hkappa0, hearly⟩ :=
    early_slab_ball_lower h0omega S hG hrho
  obtain ⟨L, hL⟩ := hW tau htau
  let kappa1 : Real := Real.exp (L - scalarCollapseWConst (Module.finrank Real E) - 1)
  have hkappa1 : 0 < kappa1 := Real.exp_pos _
  let kappa : Real := min kappa0 kappa1
  have hkappa : 0 < kappa := lt_min hkappa0 hkappa1
  refine ⟨kappa, hkappa, hrho, ?_⟩
  intro t B hBrho hB B' hc hr
  have hB'rho : B'.radius ≤ rho := hr.trans hBrho
  by_cases ht : (t : Real) ≤ tau
  · exact noncollapsed_mono_constant hkappa (min_le_left _ _)
      (hearly t ht B' hB'rho)
  · apply noncollapsed_mono_constant hkappa (min_le_right _ _)
    apply scalar_noncollapse_of_lowerW B'
      (FlowMetricBall.scalarControlled_of_radius_le B B' hc hr hB)
    intro theta htheta hscale v hv hpos hmass
    exact hL t (le_of_not_ge ht) htheta
      (hscale.trans ((sq_le_sq₀ B'.radius_pos.le hrho.le).2 hB'rho)) hv hpos hmass

theorem strongScalarNoLocalCollapsing_three
    [T2Space (TangentBundle I M)]
    {omega : Real} (h0omega : 0 < omega)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 omega h0omega))
    (hS : IsSolutionOn (I := I) S) (hDim : Module.finrank Real E = 3)
    {rho : Real} (hrho : 0 < rho) : StrongScalarNoLocalCollapsing S rho := by
  apply strongScalarNoLocalCollapsing_of_lowerW h0omega S hS.smoothMetric hrho
  intro a ha
  let tauMax : Real := rho ^ 2 + (omega - a) + 1
  obtain ⟨L, hL⟩ := w_span_uniform (I := I) (M := M) S hS hDim
    (a₀ := a / 2) (tauMax := tauMax) (half_lt_self ha)
  refine ⟨L, ?_⟩
  intro t hta theta htheta hthetarho v hv hpos hmass
  have htomega : (t : Real) < omega := t.2.2
  let b : Real := ((t : Real) + omega) / 2
  have htb : (t : Real) ≤ b := by dsimp only [b]; linarith
  have hbomega : b < omega := by dsimp only [b]; linarith
  have hreg : Set.Icc (a / 2) b ⊆
      (RealTimeInterval.closedOpen 0 omega h0omega).regular := by
    intro s hs
    exact ⟨(half_pos ha).trans_le hs.1, hs.2.trans_lt hbomega⟩
  have hbudget : theta + ((t : Real) - a) < tauMax := by
    dsimp only [tauMax]
    linarith
  exact hL (hta.trans htb) hreg (t : Real) ⟨hta, htb⟩ htheta hbudget hv hpos hmass

theorem spatialNoLocalCollapsing_three
    [T2Space (TangentBundle I M)]
    {omega : Real} (h0omega : 0 < omega)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 omega h0omega))
    (hS : IsSolutionOn (I := I) S) (hDim : Module.finrank Real E = 3)
    {rho : Real} (hrho : 0 < rho) : SpatialNoLocalCollapsing S rho := by
  let c := scalarFromRmRadius (Module.finrank Real E)
  have hc : 0 < c := scalarFromRmRadius_pos _
  have h := spatialNoLocalCollapsing_of_strongScalar
    (strongScalarNoLocalCollapsing_three h0omega S hS hDim (div_pos hrho hc))
  have hscale : scalarFromRmRadius (Module.finrank Real E) * (rho / c) = rho := by
    change c * (rho / c) = rho
    field_simp [hc.ne']
  rwa [hscale] at h

end

end DifferentialGeometry.RicciFlow.Perelman

end ScalarNoncollapse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure MeasureTheory Set
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

theorem exists_scalar_doubling_scale [T2Space (TangentBundle I M)]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hdim : 2 ≤ Module.finrank ℝ E) {time : RealTimeInterval.FlowTime D}
    (B : FlowMetricBall S time) (hB : B.IsScalarControlled) :
    ∃ B' : FlowMetricBall S time,
      B'.center = B.center ∧ B'.radius ≤ B.radius ∧ B'.IsScalarControlled ∧
      B'.volume.toReal / B'.radius ^ Module.finrank ℝ E ≤
        B.volume.toReal / B.radius ^ Module.finrank ℝ E ∧
      B'.volume.toReal ≤ (3 : ℝ) ^ Module.finrank ℝ E *
        (riemannianVolumeMeasure I M (S.base.metric (time : ℝ))
          (riemannianBallOf (I := I) (S.base.metric (time : ℝ)) B'.center (B'.radius / 2))).toReal := by
  let n := Module.finrank ℝ E
  let V : ℕ → ℝ := fun j => (B.dyadic j).volume.toReal
  let W : ℕ → ℝ := fun j => V j / (B.dyadic j).radius ^ n
  have hrad : ∀ j : ℕ, (B.dyadic j).radius ≤ B.radius := by
    intro j
    rw [FlowMetricBall.dyadic_radius]
    exact mul_le_of_le_one_left B.radius_pos.le
      (pow_le_one₀ (by norm_num) (by norm_num))
  have hK : ({(time : ℝ)} : Set ℝ) ⊆ D.carrier := by
    intro t ht
    rcases Set.mem_singleton_iff.mp ht with rfl
    exact time.2
  obtain ⟨ε, hε, hvol⟩ := DifferentialGeometry.Geometry.Riemannian.VolumeComparison.exists_uniform_small_ball_volume_lower_bound_of_compact_family S.family.metric hG
    isCompact_singleton hK B.radius_pos
  let μ := riemannianVolumeMeasure I M (S.base.metric (time : ℝ))
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hfinite (j : ℕ) : (B.dyadic j).volume ≠ ⊤ := by
    change volumeMeasureOn S.family time (B.dyadic j).set ≠ ⊤
    rw [volumeMeasureOn_eq_metric, SolutionOn.family_metric]
    exact measure_ne_top μ _
  have hlow : ∀ j : ℕ, ε ≤ W j := by
    intro j
    have hv : ENNReal.ofReal ε * ENNReal.ofReal (B.dyadic j).radius ^ n ≤
        (B.dyadic j).volume := by
      simpa only [n, FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
        FlowMetricBall.dyadic, FlowMetricBall.shrink,
        volumeMeasureOn_eq_metric, SolutionOn.family_metric] using
          hvol (time : ℝ) (Set.mem_singleton _) B.center (B.dyadic j).radius
            (B.dyadic j).radius_pos (hrad j)
    have hvreal := ENNReal.toReal_mono (hfinite j) hv
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hε.le,
      ENNReal.toReal_ofReal (B.dyadic j).radius_pos.le] at hvreal
    exact (le_div_iff₀ (pow_pos (B.dyadic j).radius_pos n)).2 hvreal
  have hn : n ≠ 0 := by
    dsimp only [n]
    exact Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hdim)
  have hq : (2 / 3 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn
  obtain ⟨j, hjdrop, hjbase⟩ := DifferentialGeometry.Analysis.Calculus.exists_drop_lower W
    (q := (2 / 3 : ℝ) ^ n) (pow_nonneg (by norm_num) n) hq
    (fun k => div_nonneg ENNReal.toReal_nonneg (pow_nonneg (B.dyadic k).radius_pos.le n))
    hε (Filter.Eventually.of_forall hlow)
  refine ⟨B.dyadic j, rfl, hrad j,
    FlowMetricBall.scalarControlled_of_radius_le B (B.dyadic j) rfl (hrad j) hB,
    ?_, ?_⟩
  · simpa only [W, V, n, FlowMetricBall.dyadic, FlowMetricBall.shrink,
      pow_zero, one_mul] using hjbase
  · have hrn : 0 < (B.dyadic j).radius ^ n := pow_pos (B.dyadic j).radius_pos n
    have htwo : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hthree : 0 < (3 : ℝ) ^ n := pow_pos (by norm_num) n
    have hsuc : (B.dyadic (j + 1)).radius ^ n = (B.dyadic j).radius ^ n / (2 : ℝ) ^ n := by
      rw [FlowMetricBall.dyadic_succ_radius, div_pow]
    have hdrop : (2 : ℝ) ^ n * (V j / (B.dyadic j).radius ^ n) / (3 : ℝ) ^ n <
        V (j + 1) / ((B.dyadic j).radius ^ n / (2 : ℝ) ^ n) := by
      simpa only [W, hsuc, div_pow, div_mul_eq_mul_div] using hjdrop
    have hV : V j < (3 : ℝ) ^ n * V (j + 1) := by
      have hcross := (div_lt_div_iff₀ hthree (div_pos hrn htwo)).1 hdrop
      have hcancel : ((2 : ℝ) ^ n * (V j / (B.dyadic j).radius ^ n)) *
          ((B.dyadic j).radius ^ n / (2 : ℝ) ^ n) = V j := by
        rw [mul_comm ((2 : ℝ) ^ n) (V j / (B.dyadic j).radius ^ n), mul_assoc,
          mul_div_assoc', mul_div_cancel_left₀ _ htwo.ne', div_mul_cancel₀ _ hrn.ne']
      rw [hcancel] at hcross
      simpa only [mul_comm] using hcross
    have hVsuc : V (j + 1) =
        (riemannianVolumeMeasure I M (S.base.metric (time : ℝ))
          (riemannianBallOf (I := I) (S.base.metric (time : ℝ))
            (B.dyadic j).center ((B.dyadic j).radius / 2))).toReal := by
      simp only [V, FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
        volumeMeasureOn_eq_metric, SolutionOn.family_metric,
        FlowMetricBall.dyadic_succ_radius, riemannianBallOf]
      rfl
    rw [hVsuc] at hV
    exact hV.le

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end
