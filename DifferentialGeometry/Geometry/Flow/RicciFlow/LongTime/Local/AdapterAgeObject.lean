module

public import DifferentialGeometry.Analysis.Asymptotics.SelectionScaling
public import DifferentialGeometry.Analysis.Calculus.SelectionScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HistoryRescale
public import DifferentialGeometry.Topology.SigmaCompactOpen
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
import all Mathlib.Data.FunLike.Basic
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

theorem CutoffParameters.rescale_eval (p : CutoffParameters) (μ : ℝ) (hμ : 0 < μ) (T : ℝ) :
    (p.rescale μ hμ).delta (T / μ) = p.delta T ∧
    (p.rescale μ hμ).neckRadius (T / μ) = p.neckRadius T / Real.sqrt μ ∧
    (p.rescale μ hμ).protectedRadius (T / μ) = p.protectedRadius T / Real.sqrt μ := by
  simp only [Topology.CutoffParameters.rescale, mul_div_cancel₀ T hμ.ne', and_self]

section Neck

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def NormalizedNeck.rescale {h : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}
    (N : NormalizedNeck h δ k) (μ : ℝ) (hμ : 0 < μ) :
    NormalizedNeck (scaleMetric μ⁻¹ (inv_pos.mpr hμ) h) δ k where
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

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

private local instance stageSecondCountable_P6N : SecondCountableTopology P.Carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace P.Carrier

private theorem cast_val_heq_P6N {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    (q : ∀ U : TopologicalSpace.Opens P.Carrier, SmoothRiemannianMetric ThreeModel U → Prop)
    (g : {g : SmoothRiemannianMetric ThreeModel U // q U g}) : HEq (h ▸ g).1 g.1 := by
  cases h
  rfl

theorem TerminalLimitMetric.rescale_metric_heq (L : G.TerminalLimitMetric) (μ : ℝ)
    (hμ : 0 < μ) :
    HEq (L.rescale μ hμ).metric (scaleMetric μ⁻¹ (inv_pos.mpr hμ) L.metric) :=
  cast_val_heq_P6N (G.rescale_terminalRegularOpen μ hμ).symm
    (fun U gbar => ∀ K : Set U, IsCompact K → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ d ∈ Ico (a / μ) (s / μ), ∀ t ∈ Ioo d (s / μ), ∀ x ∈ K,
        DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm j
          (((G.rescale μ hμ).flow.base.metric t).restrictOpen U) gbar gbar x < ε)
    ⟨scaleMetric μ⁻¹ (inv_pos.mpr hμ) L.metric, L.rescale_converges μ hμ⟩

def castNeck {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    {g : SmoothRiemannianMetric ThreeModel U} {g' : SmoothRiemannianMetric ThreeModel V}
    (hg : HEq g g') {δ : ℝ} {k : ℕ} (N : NormalizedNeck g δ k) : NormalizedNeck g' δ k := by
  subst h
  exact (eq_of_heq hg) ▸ N

theorem castNeck_chart_val {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    {g : SmoothRiemannianMetric ThreeModel U} {g' : SmoothRiemannianMetric ThreeModel V}
    (hg : HEq g g') {δ : ℝ} {k : ℕ} (N : NormalizedNeck g δ k) (x : neckBuffer δ) :
    ((castNeck h hg N).chart x).1 = (N.chart x).1 := by
  subst h
  obtain rfl := eq_of_heq hg
  rfl

theorem castNeck_normalizedMetric {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    {g : SmoothRiemannianMetric ThreeModel U} {g' : SmoothRiemannianMetric ThreeModel V}
    (hg : HEq g g') {δ : ℝ} {k : ℕ} (N : NormalizedNeck g δ k) :
    (castNeck h hg N).normalizedMetric = N.normalizedMetric := by
  subst h
  obtain rfl := eq_of_heq hg
  rfl

theorem castNeck_scale {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    {g : SmoothRiemannianMetric ThreeModel U} {g' : SmoothRiemannianMetric ThreeModel V}
    (hg : HEq g g') {δ : ℝ} {k : ℕ} (N : NormalizedNeck g δ k) :
    (castNeck h hg N).scale = N.scale := by
  subst h
  obtain rfl := eq_of_heq hg
  rfl

def TerminalLimitMetric.rescaleNeck (L : G.TerminalLimitMetric) {δ : ℝ} {k : ℕ}
    (N : NormalizedNeck L.metric δ k) (μ : ℝ) (hμ : 0 < μ) :
    NormalizedNeck (L.rescale μ hμ).metric δ k :=
  castNeck (G.rescale_terminalRegularOpen μ hμ).symm
    (L.rescale_metric_heq μ hμ).symm (N.rescale μ hμ)

theorem TerminalLimitMetric.rescaleNeck_chart_val (L : G.TerminalLimitMetric) {δ : ℝ}
    {k : ℕ} (N : NormalizedNeck L.metric δ k) (μ : ℝ) (hμ : 0 < μ) (x : neckBuffer δ) :
    ((L.rescaleNeck N μ hμ).chart x).1 = (N.chart x).1 :=
  castNeck_chart_val _ _ (N.rescale μ hμ) x

theorem TerminalLimitMetric.rescaleNeck_normalizedMetric (L : G.TerminalLimitMetric)
    {δ : ℝ} {k : ℕ} (N : NormalizedNeck L.metric δ k) (μ : ℝ) (hμ : 0 < μ) :
    (L.rescaleNeck N μ hμ).normalizedMetric = N.normalizedMetric :=
  castNeck_normalizedMetric _ _ (N.rescale μ hμ)

theorem TerminalLimitMetric.rescaleNeck_scale (L : G.TerminalLimitMetric) {δ : ℝ} {k : ℕ}
    (N : NormalizedNeck L.metric δ k) (μ : ℝ) (hμ : 0 < μ) :
    (L.rescaleNeck N μ hμ).scale = μ * N.scale :=
  castNeck_scale _ _ (N.rescale μ hμ)

end OrientedThreeStage.IncomingSlab

namespace ObservedHistory

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount}

theorem rescale_left_lt_iff {μ T r b : ℝ} (hμ : 0 < μ) :
    T / μ - (r / Real.sqrt μ) ^ 2 < b / μ ↔ T - r ^ 2 < b := by
  rw [div_pow, Real.sq_sqrt hμ.le, ← sub_div]
  exact div_lt_div_iff_of_pos_right hμ

private theorem rescale_time_mul_P6N {μ T r v : ℝ} (hμ : 0 < μ) :
    μ * (T / μ + (r / Real.sqrt μ) ^ 2 * v) = T + r ^ 2 * v := by
  rw [div_pow, Real.sq_sqrt hμ.le]
  field_simp

private theorem rescale_le_iff_P6N {μ T r v c : ℝ} (hμ : 0 < μ) :
    c / μ ≤ T / μ + (r / Real.sqrt μ) ^ 2 * v ↔ c ≤ T + r ^ 2 * v := by
  rw [div_pow, Real.sq_sqrt hμ.le, show T / μ + r ^ 2 / μ * v = (T + r ^ 2 * v) / μ by ring]
  exact div_le_div_iff_of_pos_right hμ

private theorem rescale_lt_iff_P6N {μ T r v c : ℝ} (hμ : 0 < μ) :
    T / μ + (r / Real.sqrt μ) ^ 2 * v < c / μ ↔ T + r ^ 2 * v < c := by
  rw [div_pow, Real.sq_sqrt hμ.le, show T / μ + r ^ 2 / μ * v = (T + r ^ 2 * v) / μ by ring]
  exact div_lt_div_iff_of_pos_right hμ

private theorem rescale_coeff_P6N {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (X : ℝ) :
    ((r / Real.sqrt μ) ^ 2)⁻¹ * (μ⁻¹ * X) = (r ^ 2)⁻¹ * X := by
  rw [div_pow, Real.sq_sqrt hμ.le]
  field_simp

def IncomingBackwardNeck.rescale {δ : ℝ} {k : ℕ}
    {neck : NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}
    (B : IncomingBackwardNeck H i neck r) (μ : ℝ) (hμ : 0 < μ) :
    IncomingBackwardNeck (H.rescale μ hμ) i
      ((H.event i).terminal.rescaleNeck neck μ hμ) (r / Real.sqrt μ) where
  radius_pos := div_pos B.radius_pos (Real.sqrt_pos.mpr hμ)
  left_nonneg := by
    change 0 ≤ H.time i.succ / μ - (r / Real.sqrt μ) ^ 2
    rw [div_pow, Real.sq_sqrt hμ.le, ← sub_div]
    exact div_nonneg B.left_nonneg hμ.le
  stageChart := fun j hj ha => B.stageChart j hj ((rescale_left_lt_iff hμ).mp ha)
  stageChart_smooth := fun j hj ha => B.stageChart_smooth j hj _
  terminal_chart := by
    intro ha x
    exact (B.terminal_chart _ x).trans
      (OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescaleNeck_chart_val _ _ _ _ x).symm
  crossing := by
    intro j hj next ha hn x
    exact B.crossing j hj ((rescale_left_lt_iff hμ).mp ha)
      ((rescale_left_lt_iff hμ).mp hn) x
  metric := B.metric
  terminal_metric := by
    rw [B.terminal_metric]
    exact (OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescaleNeck_normalizedMetric
      _ _ _ _).symm
  metric_on_slab := by
    intro j hj ha v hv h1 h2 x V W
    have h1' := (rescale_le_iff_P6N hμ).mp h1
    have h2' := (rescale_lt_iff_P6N hμ).mp h2
    rw [B.metric_on_slab j hj ((rescale_left_lt_iff hμ).mp ha) v hv h1' h2' x V W]
    change _ = ((r / Real.sqrt μ) ^ 2)⁻¹ *
      (((H.event j).rescale μ hμ).incoming.flow.base.metric
        (H.time i.succ / μ + (r / Real.sqrt μ) ^ 2 * v)).inner _ _ _
    rw [MetricCutCapEvent.rescale_incoming_metric, rescale_time_mul_P6N hμ]
    change _ = ((r / Real.sqrt μ) ^ 2)⁻¹ * (μ⁻¹ * _)
    exact (rescale_coeff_P6N hμ B.radius_pos _).symm
  timeDifferenceJet := B.timeDifferenceJet
  timeDifferenceJet_eq := B.timeDifferenceJet_eq
  parabolic_closeness := B.parabolic_closeness
  metric_smooth := B.metric_smooth

end ObservedHistory

namespace RetainedCoreHistory

theorem eventually_rescaled_scalar_ge {P : ℕ → OrientedThreeStage.{u}} {a s : ℕ → ℝ}
    (G : ∀ n, (P n).IncomingSlab (a n) (s n)) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {t r : ℕ → ℝ}
    (σ : ℕ → ℝ) (y : ∀ n, (P n).Carrier) (hμ : ∀ n, 0 < a₀ + σ n)
    (hQ : ∀ n, 0 < (G n).flow.scalar (σ n) (y n))
    (hσ : ∀ n, t n - r n ^ 2 / 2 ≤ σ n) (hr : ∀ n, r n ^ 2 ≤ t n)
    (htQ : Tendsto (fun n => t n * (G n).flow.scalar (σ n) (y n)) atTop atTop) (Λ : ℝ) :
    ∀ᶠ n in atTop, Λ ≤ ((G n).rescale (a₀ + σ n) (hμ n)).flow.scalar (σ n / (a₀ + σ n)) (y n) ∧
      ((G n).rescale (a₀ + σ n) (hμ n)).flow.scalar (σ n / (a₀ + σ n)) (y n) *
          (σ n / (a₀ + σ n)) = (G n).flow.scalar (σ n) (y n) * σ n := by
  have hage := DifferentialGeometry.Analysis.tendsto_age_mul_of_selection ha₀ hQ hσ hr htQ
  filter_upwards [hage.eventually_ge_atTop Λ] with n hn
  refine ⟨?_, rescale_scalar_mul_time (G n) _ (hμ n) (σ n) (y n)⟩
  rw [rescale_scalar, mul_div_cancel₀ _ (hμ n).ne']
  exact hn

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
