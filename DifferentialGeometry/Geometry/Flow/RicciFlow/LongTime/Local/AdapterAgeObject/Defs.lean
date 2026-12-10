module

public import DifferentialGeometry.Analysis.Calculus.Inequalities.Elementary
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Metric
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRescaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def CutoffParameters.rescale (p : CutoffParameters) (μ : ℝ) (hμ : 0 < μ) :
    CutoffParameters where
  delta t := p.delta (μ * t)
  neckRadius t := p.neckRadius (μ * t) / Real.sqrt μ
  protectedRadius t := p.protectedRadius (μ * t) / Real.sqrt μ
  delta_pos _ ht := p.delta_pos _ (mul_nonneg hμ.le ht)
  delta_lt_one _ ht := p.delta_lt_one _ (mul_nonneg hμ.le ht)
  neckRadius_pos _ ht :=
    div_pos (p.neckRadius_pos _ (mul_nonneg hμ.le ht)) (Real.sqrt_pos.mpr hμ)
  protectedRadius_pos _ ht :=
    div_pos (p.protectedRadius_pos _ (mul_nonneg hμ.le ht)) (Real.sqrt_pos.mpr hμ)
  fixed := p.fixed
  modelRadius := p.modelRadius
  modelRadius_pos := p.modelRadius_pos
  modelOrder := p.modelOrder
  modelAccuracy := p.modelAccuracy
  modelAccuracy_pos := p.modelAccuracy_pos
  recenterConstant := p.recenterConstant
  recenterConstant_ge_four := p.recenterConstant_ge_four

section Neck

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.rescale {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ : ℝ} {k : ℕ}
    (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck h δ k) (μ : ℝ) (hμ : 0 < μ) :
    DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (scaleMetric μ⁻¹ (inv_pos.mpr hμ) h) δ k where
  delta_pos := N.delta_pos
  delta_lt_one := N.delta_lt_one
  sphereMark := N.sphereMark
  center := N.center
  chart := N.chart
  chart_smooth := N.chart_smooth
  marked := N.marked
  scale := μ * N.scale
  scale_pos := mul_pos hμ N.scale_pos
  scale_scalar := by
    rw [metricScalarAt_scaleMetric, inv_inv, N.scale_scalar]
  normalizedMetric := N.normalizedMetric
  normalized_inner := by
    intro x V W
    rw [N.normalized_inner x V W, scaleMetric_inner]
    field_simp
  closeness := N.closeness

end Neck

namespace OrientedThreeStage.IncomingSlab

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

private theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.cast_val_heq_P6N {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    (q : ∀ U : TopologicalSpace.Opens P.Carrier, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U → Prop)
    (g : {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U // q U g}) : HEq (h ▸ g).1 g.1 := by
  cases h
  rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescale_metric_heq (L : G.TerminalLimitMetric) (μ : ℝ)
    (hμ : 0 < μ) :
    HEq (L.rescale μ hμ).metric (scaleMetric μ⁻¹ (inv_pos.mpr hμ) L.metric) :=
  DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.cast_val_heq_P6N (G.rescale_terminalRegularOpen μ hμ).symm
    (fun U gbar => ∀ K : Set U, IsCompact K → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ d ∈ Ico (a / μ) (s / μ), ∀ t ∈ Ioo d (s / μ), ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j
          (((G.rescale μ hμ).flow.metric t).restrictOpen U) gbar gbar x < ε)
    ⟨scaleMetric μ⁻¹ (inv_pos.mpr hμ) L.metric, L.rescale_converges μ hμ⟩

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hg : HEq g g') {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck g δ k) : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck g' δ k := by
  subst h
  exact (eq_of_heq hg) ▸ N

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck_chart_val {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hg : HEq g g') {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck g δ k) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
    ((DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck h hg N).chart x).1 = (N.chart x).1 := by
  subst h
  obtain rfl := eq_of_heq hg
  rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck_normalizedMetric {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hg : HEq g g') {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck g δ k) :
    (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck h hg N).normalizedMetric = N.normalizedMetric := by
  subst h
  obtain rfl := eq_of_heq hg
  rfl

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescaleNeck (L : G.TerminalLimitMetric) {δ : ℝ} {k : ℕ}
    (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k) (μ : ℝ) (hμ : 0 < μ) :
    DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (L.rescale μ hμ).metric δ k :=
  DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck (G.rescale_terminalRegularOpen μ hμ).symm
    (L.rescale_metric_heq μ hμ).symm (N.rescale μ hμ)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescaleNeck_chart_val (L : G.TerminalLimitMetric) {δ : ℝ}
    {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k) (μ : ℝ) (hμ : 0 < μ) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
    ((L.rescaleNeck N μ hμ).chart x).1 = (N.chart x).1 :=
  DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck_chart_val _ _ (N.rescale μ hμ) x

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescaleNeck_normalizedMetric (L : G.TerminalLimitMetric)
    {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k) (μ : ℝ) (hμ : 0 < μ) :
    (L.rescaleNeck N μ hμ).normalizedMetric = N.normalizedMetric :=
  DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck_normalizedMetric _ _ (N.rescale μ hμ)

end OrientedThreeStage.IncomingSlab

namespace ObservedHistory

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale_time_mul_P6N {μ T r v : ℝ} (hμ : 0 < μ) :
    μ * (T / μ + (r / Real.sqrt μ) ^ 2 * v) = T + r ^ 2 * v := by
  rw [div_pow, Real.sq_sqrt hμ.le]
  field_simp

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale_le_iff_P6N {μ T r v c : ℝ} (hμ : 0 < μ) :
    c / μ ≤ T / μ + (r / Real.sqrt μ) ^ 2 * v ↔ c ≤ T + r ^ 2 * v := by
  rw [div_pow, Real.sq_sqrt hμ.le, show T / μ + r ^ 2 / μ * v = (T + r ^ 2 * v) / μ by ring]
  exact div_le_div_iff_of_pos_right hμ

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale_lt_iff_P6N {μ T r v c : ℝ} (hμ : 0 < μ) :
    T / μ + (r / Real.sqrt μ) ^ 2 * v < c / μ ↔ T + r ^ 2 * v < c := by
  rw [div_pow, Real.sq_sqrt hμ.le, show T / μ + r ^ 2 / μ * v = (T + r ^ 2 * v) / μ by ring]
  exact div_lt_div_iff_of_pos_right hμ

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale_coeff_P6N {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (X : ℝ) :
    ((r / Real.sqrt μ) ^ 2)⁻¹ * (μ⁻¹ * X) = (r ^ 2)⁻¹ * X := by
  rw [div_pow, Real.sq_sqrt hμ.le]
  field_simp

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.IncomingBackwardNeck.rescale {δ : ℝ} {k : ℕ}
    {neck : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}
    (B : IncomingBackwardNeck H i neck r) (μ : ℝ) (hμ : 0 < μ) :
    IncomingBackwardNeck (H.rescale μ hμ) i
      ((H.event i).terminal.rescaleNeck neck μ hμ) (r / Real.sqrt μ) where
  radius_pos := div_pos B.radius_pos (Real.sqrt_pos.mpr hμ)
  left_nonneg := by
    change 0 ≤ H.time i.succ / μ - (r / Real.sqrt μ) ^ 2
    rw [div_pow, Real.sq_sqrt hμ.le, ← sub_div]
    exact div_nonneg B.left_nonneg hμ.le
  stageChart := fun j hj ha => B.stageChart j hj ((DifferentialGeometry.Analysis.rescale_left_lt_iff hμ).mp ha)
  stageChart_smooth := fun j hj ha => B.stageChart_smooth j hj _
  terminal_chart := by
    intro ha x
    exact (B.terminal_chart _ x).trans
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescaleNeck_chart_val _ _ _ _ x).symm
  crossing := by
    intro j hj next ha hn x
    exact B.crossing j hj ((DifferentialGeometry.Analysis.rescale_left_lt_iff hμ).mp ha)
      ((DifferentialGeometry.Analysis.rescale_left_lt_iff hμ).mp hn) x
  metric := B.metric
  terminal_metric := by
    rw [B.terminal_metric]
    exact (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescaleNeck_normalizedMetric
      _ _ _ _).symm
  metric_on_slab := by
    intro j hj ha v hv h1 h2 x V W
    have h1' := (EventData.ObservedHistory.rescale_le_iff_P6N hμ).mp h1
    have h2' := (EventData.ObservedHistory.rescale_lt_iff_P6N hμ).mp h2
    rw [B.metric_on_slab j hj ((DifferentialGeometry.Analysis.rescale_left_lt_iff hμ).mp ha) v hv h1' h2' x V W]
    change _ = ((r / Real.sqrt μ) ^ 2)⁻¹ *
      (((H.event j).rescale μ hμ).incoming.flow.metric
        (H.time i.succ / μ + (r / Real.sqrt μ) ^ 2 * v)).inner _ _ _
    rw [EventData.MetricCutCapEvent.rescale_incoming_metric, EventData.ObservedHistory.rescale_time_mul_P6N hμ]
    change _ = ((r / Real.sqrt μ) ^ 2)⁻¹ * (μ⁻¹ * _)
    exact (EventData.ObservedHistory.rescale_coeff_P6N hμ B.radius_pos _).symm
  timeDifferenceJet := B.timeDifferenceJet
  timeDifferenceJet_eq := B.timeDifferenceJet_eq
  parabolic_closeness := B.parabolic_closeness
  metric_smooth := B.metric_smooth

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
