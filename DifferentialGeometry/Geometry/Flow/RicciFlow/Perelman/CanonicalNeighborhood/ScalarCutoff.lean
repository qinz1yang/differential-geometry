module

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

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle Set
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

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle MeasureTheory Set Function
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
