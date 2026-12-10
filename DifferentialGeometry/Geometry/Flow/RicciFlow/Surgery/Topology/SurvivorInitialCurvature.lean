module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorChartFlow
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DeepTransportHistory
public import DifferentialGeometry.Analysis.Calculus.Derivative.Bounds
public import DifferentialGeometry.Geometry.Curvature.ScalarGradientTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.ScalarDerivativeTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Topology.Order.FiniteMonotone
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.Finite.Range
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFootprint
public import DifferentialGeometry.Geometry.Neck.NormalizedFootprint
public import DifferentialGeometry.Geometry.Neck.NormalizedLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffRemainingFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

section HistorySurvivorInitialCurvatureSource

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : EventData.ObservedHistory.{u}}

private theorem incoming_extended_riemannNorm_le_of_initial_scalar_bound
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {s : ℝ}
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (x : G.terminalRegularOpen) (A : BackwardPointTrace H first last hle x.val)
    {q Q a₀ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q) (ha₀ : 0 < a₀)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t x.val →
      |derivWithin (fun v => G.flow.scalar v x.val) (Iic t) t| ≤ C * G.flow.scalar t x.val ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q)
    (hpinch : ∀ t ∈ Ico (H.time last) s,
      InFixedHamiltonIveyRegion (G.flow.metric t) a₀ x.val)
    (htime : 2 * C * (s - H.time first) * Q ≤ 1) :
    ∀ t ∈ Icc (H.time last) s,
      Real.sqrt (normSq0S (L.extendedMetric t) x 4 (metricRm04At (L.extendedMetric t) x)) ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have hpast (t : ℝ) (ht : t ∈ Ico (H.time last) s) :
      G.riemannNorm t x.val ≤ 2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
    have hs := A.scalar_incoming_le_two_mul_initial_of_time_sub_le G hinit x.val hq hqQ
      hbound hfinal hscalar ht
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) (by positivity)) hQ.le).trans htime)
    have hr := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion (G.flow.metric t) x.val ha₀
      le_rfl (hpinch t ht) hs
    rw [max_eq_left (by positivity : 0 ≤ 2 * Q), show 2 * Q / 2 = Q by ring] at hr
    exact hr
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [L.extendedMetric_before hlt, Geometry.Neck.rmNormSq_restrictOpen]
    exact hpast t ⟨ht.1, hlt⟩
  · rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_terminal]
    apply le_of_tendsto (L.tendsto_riemannNorm x)
    filter_upwards [Ioo_mem_nhdsLT G.lt] with t ht
    exact hpast t ⟨ht.1.le, ht.2⟩

namespace ObservedHistory

variable {i : Fin H.eventCount} {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}

include hle in
private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_closed_stage_of_mem_Icc
    {t : ℝ} (ht : t ∈ Icc (H.time first) (H.time i.succ)) :
    ∃ j : Fin H.eventCount, first ≤ j.castSucc ∧ j.castSucc ≤ i.castSucc ∧
      t ∈ Icc (H.time j.castSucc) (H.time j.succ) := by
  by_cases hlast : H.time i.castSucc ≤ t
  · exact ⟨i, hle, le_rfl, hlast, ht.2⟩
  have hti : t < H.time i.castSucc := lt_of_not_ge hlast
  let tH : Icc (0 : ℝ) H.horizon :=
    ⟨t, (H.time_nonneg first).trans ht.1, ht.2.trans (H.time_le_horizon_at i.succ)⟩
  let k := H.activeStage tH
  have hk : k < i.castSucc := by
    apply H.time_strictMono.lt_iff_lt.mp
    exact (H.activeStage_time_le tH).trans_lt hti
  have hkfirst : first ≤ k := H.le_activeStage tH first ht.1
  let j : Fin H.eventCount := ⟨k.val, by have := i.isLt; change k.val < H.eventCount; omega⟩
  have hn := H.activeStage_before_next tH (show k.val < H.eventCount from j.isLt)
  exact ⟨j, hkfirst, hk.le, H.activeStage_time_le tH, hn.le⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.riemannNorm_backwardSurvivorTerminal_le_of_scalar_bound_at_time
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hle))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = (H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
          (H.backwardSurvivorTerminalFace first i hle))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = H.backwardSurvivorTerminalFaceMetric first i hle t)
    (z : H.backwardSurvivorTerminalFace first i hle)
    (j₀ : Fin H.eventCount) (hfirst : first ≤ j₀.castSucc) (hj₀ : j₀.castSucc ≤ i.castSucc)
    {q Q a₀ τ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q) (ha₀ : 0 < a₀)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc (hfirst.trans hf) hl z.val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc (hfirst.trans hf) hl z.val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first i.castSucc hle j.castSucc (hfirst.trans hf) hl z.val) ^ 2)
    (hτ : τ ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ))
    (hscalar : (H.event j₀).incoming.flow.scalar τ
      (H.backwardSurvivorMap first i.castSucc hle j₀.castSucc
        hfirst hj₀ z.val) ≤ Q)
    (hpinch : ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ), τ ≤ t →
        InFixedHamiltonIveyRegion ((H.event j).incoming.flow.metric t) a₀
          (H.backwardSurvivorMap first i.castSucc hle j.castSucc (hfirst.trans hf) hl z.val))
    (htime : 2 * C * (H.time i.succ - τ) * Q ≤ 1) :
    ∀ t ∈ Icc τ (H.time i.succ),
      Real.sqrt (normSq0S (G t) z 4 (metricRm04At (G t) z)) ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
  let A : BackwardPointTrace H first i.castSucc hle z.val.val := Classical.choice z.val.property
  have heq (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ i.castSucc) :
      H.backwardSurvivorMap first i.castSucc hle j hf hl z.val = A.point j hf hl :=
    H.backwardSurvivorMap_eq_point first i.castSucc hle j hf hl z.val A
  have hscalarA : (H.event j₀).incoming.flow.scalar τ (A.point j₀.castSucc hfirst hj₀) ≤ Q := by
    rw [← heq]
    exact hscalar
  intro t ht
  obtain ⟨j, hf₀, hl, htj⟩ := EventData.ObservedHistory.exists_closed_stage_of_mem_Icc (hle := hj₀)
    (show t ∈ Icc (H.time j₀.castSucc) (H.time i.succ) from ⟨hτ.1.trans ht.1, ht.2⟩)
  have hf := hfirst.trans hf₀
  have hj : j₀ ≤ j := Fin.castSucc_le_castSucc_iff.mp hf₀
  have hboundA : ∀ l : Fin H.eventCount, ∀ hf' : j₀.castSucc ≤ l.castSucc,
      ∀ hl' : l.castSucc ≤ j.castSucc, ∀ s ∈ Ioo (H.time l.castSucc) (H.time l.succ),
      q < (H.event l).incoming.flow.scalar s (A.point l.castSucc (hfirst.trans hf') (hl'.trans hl)) →
      |derivWithin (fun v => (H.event l).incoming.flow.scalar v
        (A.point l.castSucc (hfirst.trans hf') (hl'.trans hl))) (Iic s) s| ≤
        C * (H.event l).incoming.flow.scalar s (A.point l.castSucc (hfirst.trans hf') (hl'.trans hl)) ^ 2 := by
    intro l hf' hl'
    simpa only [heq] using hbound l hf' (hl'.trans hl)
  have htimej : 2 * C * (H.time j.succ - τ) * Q ≤ 1 := by
    apply le_trans _ htime
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (H.time_strictMono.monotone (Fin.succ_le_succ_iff.mpr hl)) τ)
        (by positivity)) (hq.trans_le hqQ).le
  by_cases he : j = i
  · subst j
    rw [hlast t htj, EventData.ObservedHistory.backwardSurvivorTerminalFaceMetric, normSq0S_metricRm04At_localPullMetric]
    apply A.extended_riemannNorm_le_of_earlier_scalar_bound_at_time hq hqQ ha₀
      j₀ i hfirst hj le_rfl hboundA hτ hscalarA
      (H.backwardSurvivorTerminalFaceMap first i hle z)
    · simp only [H.backwardSurvivorTerminalFaceMap_val, A.endpoint_eq]
    · intro s hs hτs
      simpa only [H.backwardSurvivorMap_last, H.backwardSurvivorTerminalFaceMap_val] using
        hpinch i hj₀ le_rfl s hs hτs
    · exact htime
    · exact htj
    · exact ht.1
  · have hjnext : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      have hji : j.val ≤ i.val := hl
      have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
      omega
    rw [hslabs j hf hjnext t htj, Geometry.Neck.rmNormSq_restrictOpen,
      EventData.ObservedHistory.backwardSurvivorSlabMetric, normSq0S_metricRm04At_localPullMetric]
    apply A.extended_riemannNorm_le_of_earlier_scalar_bound_at_time hq hqQ ha₀
      j₀ j hfirst hj hl hboundA hτ hscalarA
      (H.backwardSurvivorTerminalMap first i.castSucc hle j hf hjnext z.val)
    · exact heq j.castSucc hf hl
    · exact fun s hs hτs => hpinch j hf₀ hl s hs hτs
    · exact htimej
    · exact htj
    · exact ht.1

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.riemannNorm_backwardSurvivorTerminal_le_of_initial_scalar_bound
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hle))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = (H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
          (H.backwardSurvivorTerminalFace first i hle))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = H.backwardSurvivorTerminalFaceMetric first i hle t)
    (z : H.backwardSurvivorTerminalFace first i hle)
    {q Q a₀ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q) (ha₀ : 0 < a₀)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl z.val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl z.val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl z.val) ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first)
      (H.backwardSurvivorMap first i.castSucc hle first le_rfl hle z.val) ≤ Q)
    (hpinch : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.castSucc ≤ i.castSucc,
      ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ),
        InFixedHamiltonIveyRegion ((H.event j).incoming.flow.metric t) a₀
          (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl z.val))
    (htime : 2 * C * (H.time i.succ - H.time first) * Q ≤ 1) :
    ∀ t ∈ Icc (H.time first) (H.time i.succ),
      Real.sqrt (normSq0S (G t) z 4 (metricRm04At (G t) z)) ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
  let j₀ : Fin H.eventCount := ⟨first.val, lt_of_le_of_lt (show first.val ≤ i.val from hle) i.isLt⟩
  have he : j₀.castSucc = first := Fin.ext rfl
  have hτ : H.time first ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ) := by
    rw [← he]
    exact ⟨le_rfl, H.time_strictMono j₀.castSucc_lt_succ⟩
  apply EventData.ObservedHistory.riemannNorm_backwardSurvivorTerminal_le_of_scalar_bound_at_time
    G hslabs hlast z j₀ he.symm.le (he.le.trans hle) hq hqQ ha₀
  · intro j hf hl
    exact hbound j (he.symm.le.trans hf) hl
  · exact hτ
  · change metricScalarAt ((H.event j₀).incoming.flow.metric (H.time first)) _ ≤ Q
    rw [← congrArg H.time he, H.event_initial]
    exact hscalar
  · intro j hf hl t ht _
    exact hpinch j (he.symm.le.trans hf) hl t ht
  · exact htime

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.normalized_hamiltonIvey_curvature_bound
    {C₀ q a₀ : ℝ} (hq : 0 < q) (haq : 1 ≤ a₀ * q) :
    (2 * Real.sqrt 3 * (C₀ * q + max (2 * (C₀ * q)) (Real.exp 4 / a₀))) / q ≤
      2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4)) := by
  have ha₀ : 0 < a₀ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have hterm : Real.exp 4 / a₀ ≤ Real.exp 4 * q := by
    apply (div_le_iff₀ ha₀).mpr
    nlinarith [mul_le_mul_of_nonneg_left haq (Real.exp_pos 4).le]
  have hmax : max (2 * (C₀ * q)) (Real.exp 4 / a₀) ≤
      max (2 * C₀) (Real.exp 4) * q := by
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_right (le_max_left (2 * C₀) (Real.exp 4)) hq.le]
    · exact hterm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)
  apply (div_le_iff₀ hq).mpr
  nlinarith [mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2 * Real.sqrt 3)]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivor_chart_of_scalar_bound_at_time
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hle))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = (H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
          (H.backwardSurvivorTerminalFace first i hle))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = H.backwardSurvivorTerminalFaceMetric first i hle t)
    (Ξ : X → H.backwardSurvivorTerminalFace first i hle)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (j₀ : Fin H.eventCount) (hfirst : first ≤ j₀.castSucc) (hj₀ : j₀.castSucc ≤ i.castSucc)
    {r q C₀ a₀ τ : ℝ} {C : ℝ≥0} (hr : 0 < r) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hbound : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc,
      ∀ hl : j.castSucc ≤ i.castSucc, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      r < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc (hfirst.trans hf) hl (Ξ x).val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc (hfirst.trans hf) hl (Ξ x).val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first i.castSucc hle j.castSucc (hfirst.trans hf) hl (Ξ x).val) ^ 2)
    (hτ : τ ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ))
    (hscalar : ∀ x, (H.event j₀).incoming.flow.scalar τ
      (H.backwardSurvivorMap first i.castSucc hle j₀.castSucc hfirst hj₀ (Ξ x).val) ≤ C₀ * q)
    (hpinch : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc,
      ∀ hl : j.castSucc ≤ i.castSucc, ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ), τ ≤ t →
        InFixedHamiltonIveyRegion ((H.event j).incoming.flow.metric t) a₀
          (H.backwardSurvivorMap first i.castSucc hle j.castSucc (hfirst.trans hf) hl (Ξ x).val))
    (htime : 2 * C * C₀ * (q * (H.time i.succ - τ)) ≤ 1)
    (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X))
    (hmetric : ∀ t ∈ Icc (q * (τ - H.time first)) (q * (H.time i.succ - H.time first)), L.metric t =
      localPullMetric (scaleMetric q hq (G (H.time first + t / q))) Ξ hΞ) :
    ∀ t ∈ Icc (q * (τ - H.time first)) (q * (H.time i.succ - H.time first)), ∀ x : X,
      normSq0S (L.metric t) x 4 (L.rm04 t x) ≤
        (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2 := by
  intro t ht x
  have ha₀ : 0 < a₀ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have htG : H.time first + t / q ∈ Icc τ (H.time i.succ) := by
    constructor
    · have := (le_div_iff₀ hq).mpr (show (τ - H.time first) * q ≤ t by nlinarith [ht.1])
      linarith
    · have := (div_le_iff₀ hq).mpr (show t ≤ (H.time i.succ - H.time first) * q by nlinarith [ht.2])
      linarith
  have ht0 : 2 * C * (H.time i.succ - τ) * (C₀ * q) ≤ 1 := by
    nlinarith [htime]
  have hb := EventData.ObservedHistory.riemannNorm_backwardSurvivorTerminal_le_of_scalar_bound_at_time G hslabs hlast
    (Ξ x) j₀ hfirst hj₀ hr hrQ ha₀ (hbound x) hτ (hscalar x) (hpinch x) ht0 _ htG
  have hscale : Real.sqrt (normSq0S (scaleMetric q hq (G (H.time first + t / q))) (Ξ x) 4
      (metricRm04At (scaleMetric q hq (G (H.time first + t / q))) (Ξ x))) =
      Real.sqrt (normSq0S (G (H.time first + t / q)) (Ξ x) 4
        (metricRm04At (G (H.time first + t / q)) (Ξ x))) / q := by
    convert! CurvatureOperator.Derivatives.curvDerivNorm_scaleMetric
      (G (H.time first + t / q)) q hq 0 (Ξ x) using 1
    simp only [pow_zero, mul_one]
    rfl
  have hn : Real.sqrt (normSq0S (L.metric t) x 4 (L.rm04 t x)) ≤
      2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4)) := by
    change Real.sqrt (normSq0S (L.metric t) x 4 (metricRm04At (L.metric t) x)) ≤ _
    rw [hmetric t ht, normSq0S_metricRm04At_localPullMetric, hscale]
    exact (div_le_div_of_nonneg_right hb hq.le).trans
      (EventData.ObservedHistory.normalized_hamiltonIvey_curvature_bound hq haq)
  exact (Real.sqrt_le_iff.mp hn).2

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivor_chart_of_initial_scalar_bound
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hle))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = (H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
          (H.backwardSurvivorTerminalFace first i hle))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = H.backwardSurvivorTerminalFaceMetric first i hle t)
    (Ξ : X → H.backwardSurvivorTerminalFace first i hle)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first i.castSucc hle first le_rfl hle (Ξ x).val = J x)
    {r q C₀ a₀ : ℝ} {C : ℝ≥0} (hr : 0 < r) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hbound : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc,
      ∀ hl : j.castSucc ≤ i.castSucc, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      r < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl (Ξ x).val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl (Ξ x).val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl (Ξ x).val) ^ 2)
    (hscalar : ∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q)
    (hpinch : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc,
      ∀ hl : j.castSucc ≤ i.castSucc, ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ),
        InFixedHamiltonIveyRegion ((H.event j).incoming.flow.metric t) a₀
          (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl (Ξ x).val))
    (htime : 2 * C * C₀ * (q * (H.time i.succ - H.time first)) ≤ 1)
    (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X))
    (hmetric : ∀ t ∈ Icc 0 (q * (H.time i.succ - H.time first)), L.metric t =
      localPullMetric (scaleMetric q hq (G (H.time first + t / q))) Ξ hΞ) :
    ∀ t ∈ Icc 0 (q * (H.time i.succ - H.time first)), ∀ x : X,
      normSq0S (L.metric t) x 4 (L.rm04 t x) ≤
        (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2 := by
  let j₀ : Fin H.eventCount := ⟨first.val, lt_of_le_of_lt (show first.val ≤ i.val from hle) i.isLt⟩
  have he : j₀.castSucc = first := Fin.ext rfl
  have hτ : H.time first ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ) := by
    rw [← he]
    exact ⟨le_rfl, H.time_strictMono j₀.castSucc_lt_succ⟩
  have hnormalized := EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivor_chart_of_scalar_bound_at_time
    G hslabs hlast Ξ hΞ j₀ he.symm.le (he.le.trans hle) hr hq hrQ haq
    (fun x j hf hl => hbound x j (he.symm.le.trans hf) hl) hτ
    (by
      intro x
      change metricScalarAt ((H.event j₀).incoming.flow.metric (H.time first)) _ ≤ C₀ * q
      rw [← congrArg H.time he, H.event_initial]
      exact (hbirth x ▸ hscalar x))
    (fun x j hf hl t ht _ => hpinch x j (he.symm.le.trans hf) hl t ht)
    htime L (by simpa only [sub_self, mul_zero] using hmetric)
  simpa only [sub_self, mul_zero] using hnormalized

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivor_chart_of_initial_fixedHamiltonIveyRegion
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hle))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = (H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
          (H.backwardSurvivorTerminalFace first i hle))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = H.backwardSurvivorTerminalFaceMetric first i hle t)
    (Ξ : X → H.backwardSurvivorTerminalFace first i hle)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first i.castSucc hle first le_rfl hle (Ξ x).val = J x)
    {r q C₀ a₀ : ℝ} {C : ℝ≥0} (hr : 0 < r) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hbound : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc,
      ∀ hl : j.castSucc ≤ i.castSucc, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      r < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl (Ξ x).val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl (Ξ x).val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl (Ξ x).val) ^ 2)
    (hscalar : ∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q)
    {parameters : CutoffParameters}
    (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (htime : 2 * C * C₀ * (q * (H.time i.succ - H.time first)) ≤ 1)
    (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X))
    (hmetric : ∀ t ∈ Icc 0 (q * (H.time i.succ - H.time first)), L.metric t =
      localPullMetric (scaleMetric q hq (G (H.time first + t / q))) Ξ hΞ) :
    ∀ t ∈ Icc 0 (q * (H.time i.succ - H.time first)), ∀ x : X,
      normSq0S (L.metric t) x 4 (L.rm04 t x) ≤
        (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2 := by
  have ha₀ : 0 < a₀ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have hp := H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hlower
  apply EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivor_chart_of_initial_scalar_bound
    G hslabs hlast Ξ hΞ J hbirth hr hq hrQ haq hbound hscalar _ htime L hmetric
  intro x j hf hl t ht
  let y := H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl (Ξ x).val
  have ht0 : 0 ≤ t := (H.time_nonneg j.castSucc).trans ht.1
  have hstage : t ∈ H.stageDomain j.castSucc := by
    simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using ht
  have hregion : InFixedHamiltonIveyRegion ((H.event j).incoming.flow.metric t) (a₀ + t) y := by
    simpa only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc] using (hp.1 j.castSucc t hstage y).1
  apply (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ a₀ y).mpr
  exact fixedHamiltonIveyRegion_antitoneOn ha₀ (by linarith : 0 < a₀ + t) (by linarith)
    ((inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ (a₀ + t) y).mp hregion)

open DifferentialGeometry.Geometry.Metric.Coordinates in
theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_normalized_backwardSurvivor_chart_solution_curvature_bound
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (Ξ : X → H.backwardSurvivorTerminalFace first i hle)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first i.castSucc hle first le_rfl hle (Ξ x).val = J x)
    {r q C₀ a₀ : ℝ} {C : ℝ≥0} (hr : 0 < r) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X)
    (hzero : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      g₀.inner x v w = q * (H.initialMetric first).inner (J x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w))
    (haq : 1 ≤ a₀ * q)
    (hbound : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc,
      ∀ hl : j.castSucc ≤ i.castSucc, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      r < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl (Ξ x).val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl (Ξ x).val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hl (Ξ x).val) ^ 2)
    (hscalar : ∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q)
    {parameters : CutoffParameters}
    (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (htime : 2 * C * C₀ * (q * (H.time i.succ - H.time first)) ≤ 1) :
    ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hle),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = (H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)) ∧
      (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
        G t = H.backwardSurvivorTerminalFaceMetric first i hle t) ∧
      ∃ L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X),
        IsSolutionOn L (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (H.time i.succ - H.time first))
            (by have ht := H.time_strictMono (hle.trans_lt i.castSucc_lt_succ); positivity)) ∧ L.metric 0 = g₀ ∧
        (∀ t, L.metric t =
          localPullMetric (scaleMetric q hq (G (H.time first + t / q))) Ξ hΞ) ∧
        (∀ (x : X) (k l : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
            (fun z : ℝ × X => chartGramMatrix (L.metric z.1) x z.2 k l)
            (Icc 0 (q * (H.time i.succ - H.time first)) ×ˢ
              (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).baseSet)) ∧
        ∀ t ∈ Icc 0 (q * (H.time i.succ - H.time first)), ∀ x : X,
          normSq0S (L.metric t) x 4 (L.rm04 t x) ≤
            (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2 := by
  obtain ⟨G, hslabs, hlast, L, hL, hLzero, hmetric, hgram⟩ :=
    H.exists_normalized_backwardSurvivor_chart_solution first i hle Ξ hΞ J hbirth q hq g₀ hzero
  refine ⟨G, hslabs, hlast, L, hL, hLzero, hmetric, hgram, ?_⟩
  exact EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivor_chart_of_initial_fixedHamiltonIveyRegion
    G hslabs hlast Ξ hΞ J hbirth hr hq hrQ haq hbound hscalar records hfixed hlower htime L
    (fun t _ => hmetric t)

section Incoming

variable {last : Fin (H.eventCount + 1)} {hle : first ≤ last} {s : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.riemannNorm_backwardSurvivorIncoming_le_of_initial_scalar_bound
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (z : H.backwardSurvivorIncomingDomain first last hle G)
    {q Q a₀ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q) (ha₀ : 0 < a₀)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) z.val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) z.val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) z.val) ^ 2)
    (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t z.val.val →
      |derivWithin (fun v => G.flow.scalar v z.val.val) (Iic t) t| ≤ C * G.flow.scalar t z.val.val ^ 2)
    (hscalar : metricScalarAt (H.initialMetric first)
      (H.backwardSurvivorMap first last hle first le_rfl hle z.val) ≤ Q)
    (hpinch : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ),
        InFixedHamiltonIveyRegion ((H.event j).incoming.flow.metric t) a₀
          (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) z.val))
    (hpinchFinal : ∀ t ∈ Ico (H.time last) s,
      InFixedHamiltonIveyRegion (G.flow.metric t) a₀ z.val.val)
    (htime : 2 * C * (s - H.time first) * Q ≤ 1) :
    ∀ t ∈ Icc (H.time first) s,
      Real.sqrt (normSq0S (gflow t) z 4 (metricRm04At (gflow t) z)) ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
  let A : BackwardPointTrace H first last hle z.val.val := Classical.choice z.val.property
  have heq (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last) :
      H.backwardSurvivorMap first last hle j hf hl z.val = A.point j hf hl :=
    H.backwardSurvivorMap_eq_point first last hle j hf hl z.val A
  have hscalarA : metricScalarAt (H.initialMetric first) (A.point first le_rfl hle) ≤ Q := by
    rw [← heq]
    exact hscalar
  have hboundA : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2 := by
    intro j hf hl
    simpa only [heq] using hbound j hf hl
  intro t ht
  by_cases hlasttime : H.time last ≤ t
  · rw [hlast t ⟨hlasttime, ht.2⟩, EventData.ObservedHistory.backwardSurvivorIncomingMetric,
      normSq0S_metricRm04At_localPullMetric]
    exact incoming_extended_riemannNorm_le_of_initial_scalar_bound G L hinit
      (H.backwardSurvivorIncomingMap first last hle G z) A hq hqQ ha₀ hboundA hfinal hscalarA
      hpinchFinal htime t ⟨hlasttime, ht.2⟩
  · have hti : t < H.time last := lt_of_not_ge hlasttime
    let tH : Icc (0 : ℝ) H.horizon :=
      ⟨t, (H.time_nonneg first).trans ht.1, hti.le.trans (H.time_le_horizon_at last)⟩
    let k := H.activeStage tH
    have hk : k < last := by
      apply H.time_strictMono.lt_iff_lt.mp
      exact (H.activeStage_time_le tH).trans_lt hti
    have hf : first ≤ k := H.le_activeStage tH first ht.1
    let j : Fin H.eventCount := ⟨k.val, by have := last.isLt; change k.val < H.eventCount; omega⟩
    have hl : j.succ ≤ last := hk
    have htj : t ∈ Icc (H.time j.castSucc) (H.time j.succ) :=
      ⟨H.activeStage_time_le tH,
        (H.activeStage_before_next tH (show k.val < H.eventCount from j.isLt)).le⟩
    rw [hslabs j hf hl t htj, Geometry.Neck.rmNormSq_restrictOpen,
      EventData.ObservedHistory.backwardSurvivorSlabMetric, normSq0S_metricRm04At_localPullMetric]
    apply A.extended_riemannNorm_le_of_initial_scalar_bound hq hqQ ha₀ hboundA hscalarA
      j hf hl (H.backwardSurvivorTerminalMap first last hle j hf hl z.val)
    · exact heq j.castSucc hf (j.castSucc_lt_succ.le.trans hl)
    · exact hpinch j hf hl
    · apply le_trans _ htime
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (sub_le_sub_right ((H.time_strictMono.monotone hl).trans G.lt.le) _)
          (by positivity)) (hq.trans_le hqQ).le
    · exact htj

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivorIncoming_chart_of_initial_scalar_bound
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G))
    (hlast : ∀ t ∈ Icc (H.time last) (s),
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x).val = J x)
    {r q C₀ a₀ : ℝ} {C : ℝ≥0} (hr : 0 < r) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hbound : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc,
      ∀ hl : j.succ ≤ last, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      r < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Ξ x).val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Ξ x).val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Ξ x).val) ^ 2)
    (hfinal : ∀ x : X, ∀ t ∈ Ioo (H.time last) s, r < G.flow.scalar t (Ξ x).val.val →
      |derivWithin (fun v => G.flow.scalar v (Ξ x).val.val) (Iic t) t| ≤
        C * G.flow.scalar t (Ξ x).val.val ^ 2)
    (hscalar : ∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q)
    (hpinch : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc,
      ∀ hl : j.succ ≤ last, ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ),
        InFixedHamiltonIveyRegion ((H.event j).incoming.flow.metric t) a₀
          (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Ξ x).val))
    (hpinchFinal : ∀ x : X, ∀ t ∈ Ico (H.time last) s,
      InFixedHamiltonIveyRegion (G.flow.metric t) a₀ (Ξ x).val.val)
    (htime : 2 * C * C₀ * (q * (s - H.time first)) ≤ 1)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X))
    (hmetric : ∀ t ∈ Icc 0 (q * (s - H.time first)), S.metric t =
      localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) :
    ∀ t ∈ Icc 0 (q * (s - H.time first)), ∀ x : X,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤
        (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2 := by
  intro t ht x
  have ha₀ : 0 < a₀ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have htG : H.time first + t / q ∈ Icc (H.time first) (s) := by
    constructor
    · have := div_nonneg ht.1 hq.le
      linarith
    · have := (div_le_iff₀ hq).mpr (show t ≤ (s - H.time first) * q by nlinarith [ht.2])
      linarith
  have hs : metricScalarAt (H.initialMetric first)
      (H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x).val) ≤ C₀ * q := by
    rw [hbirth x]
    exact hscalar x
  have ht0 : 2 * C * (s - H.time first) * (C₀ * q) ≤ 1 := by
    nlinarith [htime]
  have hb := EventData.ObservedHistory.riemannNorm_backwardSurvivorIncoming_le_of_initial_scalar_bound G L hinit
    gflow hslabs hlast (Ξ x) hr hrQ ha₀ (hbound x) (hfinal x) hs (hpinch x)
    (hpinchFinal x) ht0 _ htG
  have hscale : Real.sqrt (normSq0S (scaleMetric q hq (gflow (H.time first + t / q))) (Ξ x) 4
      (metricRm04At (scaleMetric q hq (gflow (H.time first + t / q))) (Ξ x))) =
      Real.sqrt (normSq0S (gflow (H.time first + t / q)) (Ξ x) 4
        (metricRm04At (gflow (H.time first + t / q)) (Ξ x))) / q := by
    convert! CurvatureOperator.Derivatives.curvDerivNorm_scaleMetric
      (gflow (H.time first + t / q)) q hq 0 (Ξ x) using 1
    simp only [pow_zero, mul_one]
    rfl
  have hn : Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) ≤
      2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4)) := by
    change Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x)) ≤ _
    rw [hmetric t ht, normSq0S_metricRm04At_localPullMetric, hscale]
    exact (div_le_div_of_nonneg_right hb hq.le).trans
      (EventData.ObservedHistory.normalized_hamiltonIvey_curvature_bound hq haq)
  exact (Real.sqrt_le_iff.mp hn).2

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivorIncoming_chart_of_initial_fixedHamiltonIveyRegion
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G))
    (hlast : ∀ t ∈ Icc (H.time last) (s),
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x).val = J x)
    {r q C₀ a₀ : ℝ} {C : ℝ≥0} (hr : 0 < r) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hbound : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc,
      ∀ hl : j.succ ≤ last, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      r < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Ξ x).val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Ξ x).val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Ξ x).val) ^ 2)
    (hfinal : ∀ x : X, ∀ t ∈ Ioo (H.time last) s, r < G.flow.scalar t (Ξ x).val.val →
      |derivWithin (fun v => G.flow.scalar v (Ξ x).val.val) (Iic t) t| ≤
        C * G.flow.scalar t (Ξ x).val.val ^ 2)
    (hscalar : ∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q)
    {parameters : CutoffParameters}
    (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (htime : 2 * C * C₀ * (q * (s - H.time first)) ≤ 1)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X))
    (hmetric : ∀ t ∈ Icc 0 (q * (s - H.time first)), S.metric t =
      localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) :
    ∀ t ∈ Icc 0 (q * (s - H.time first)), ∀ x : X,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤
        (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2 := by
  have ha₀ : 0 < a₀ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have hp := H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hlower
  have hstart : H.time last ∈ H.stageDomain last := by
    cases last using Fin.lastCases with
    | last =>
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last] using
        (show H.time (Fin.last H.eventCount) ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon from
          ⟨le_rfl, H.time_le_horizon⟩)
    | cast j =>
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
        (show H.time j.castSucc ∈ Ico (H.time j.castSucc) (H.time j.succ) from
          ⟨le_rfl, H.time_strictMono j.castSucc_lt_succ⟩)
  have hinitHI (x : (H.stage last).Carrier) :
      InFixedHamiltonIveyRegion (H.initialMetric last) (a₀ + H.time last) x ∧
        -3 / (a₀ + H.time last) ≤ metricScalarAt (H.initialMetric last) x := by
    simpa only [H.stageMetric_initial] using hp.1 last (H.time last) hstart x
  have hfuture := G.fixedHamiltonIveyRegion_and_scalar_lower
    (by linarith [H.time_nonneg last] : 0 < a₀ + H.time last)
    (fun x => by rw [hinit]; exact (hinitHI x).1)
    (fun x => by
      change -3 / (a₀ + H.time last) ≤ metricScalarAt (G.flow.metric (H.time last)) x
      rw [hinit]
      exact (hinitHI x).2)
  apply EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivorIncoming_chart_of_initial_scalar_bound
    G L hinit gflow hslabs hlast Ξ hΞ J hbirth hr hq hrQ haq hbound hfinal hscalar _ _ htime S hmetric
  · intro x j hf hl t ht
    let y := H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Ξ x).val
    have ht0 : 0 ≤ t := (H.time_nonneg j.castSucc).trans ht.1
    have hstage : t ∈ H.stageDomain j.castSucc := by
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using ht
    have hregion : InFixedHamiltonIveyRegion ((H.event j).incoming.flow.metric t) (a₀ + t) y := by
      simpa only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc] using (hp.1 j.castSucc t hstage y).1
    apply (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ a₀ y).mpr
    exact fixedHamiltonIveyRegion_antitoneOn ha₀ (by linarith : 0 < a₀ + t) (by linarith)
      ((inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ (a₀ + t) y).mp hregion)
  · intro x t ht
    have ht0 : 0 ≤ t := (H.time_nonneg last).trans ht.1
    have hregion : InFixedHamiltonIveyRegion (G.flow.metric t) (a₀ + t) (Ξ x).val.val := by
      simpa only [show a₀ + H.time last + t - H.time last = a₀ + t by ring] using
        (hfuture t ht (Ξ x).val.val).1
    apply (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ a₀ (Ξ x).val.val).mpr
    exact fixedHamiltonIveyRegion_antitoneOn ha₀ (by linarith : 0 < a₀ + t) (by linarith)
      ((inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ (a₀ + t) (Ξ x).val.val).mp hregion)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_normalized_backwardSurvivorIncoming_chart_solution_curvature_bound
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x).val = J x)
    {r q C₀ a₀ : ℝ} {C : ℝ≥0} (hr : 0 < r) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X)
    (hzero : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      g₀.inner x v w = q * (H.initialMetric first).inner (J x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w))
    (haq : 1 ≤ a₀ * q)
    (hbound : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc,
      ∀ hl : j.succ ≤ last, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      r < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Ξ x).val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Ξ x).val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Ξ x).val) ^ 2)
    (hfinal : ∀ x : X, ∀ t ∈ Ioo (H.time last) s, r < G.flow.scalar t (Ξ x).val.val →
      |derivWithin (fun v => G.flow.scalar v (Ξ x).val.val) (Iic t) t| ≤
        C * G.flow.scalar t (Ξ x).val.val ^ 2)
    (hscalar : ∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q)
    {parameters : CutoffParameters}
    (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (htime : 2 * C * C₀ * (q * (s - H.time first)) ≤ 1) :
    ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)) ∧
      (∀ t ∈ Icc (H.time last) s,
        gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) ∧
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X),
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (s - H.time first))
            (by have ht := (H.time_strictMono.monotone hle).trans_lt G.lt; positivity)) ∧ S.metric 0 = g₀ ∧
        (∀ t, S.metric t =
          localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) ∧
        (∀ (x : X) (k l : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
            (fun z : ℝ × X => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric z.1) x z.2 k l)
            (Icc 0 (q * (s - H.time first)) ×ˢ
              (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).baseSet)) ∧
        ∀ t ∈ Icc 0 (q * (s - H.time first)), ∀ x : X,
          normSq0S (S.metric t) x 4 (S.rm04 t x) ≤
            (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2 := by
  obtain ⟨gflow, hslabs, hlast, S, hS, hSzero, hmetric, hgram⟩ :=
    H.exists_normalized_backwardSurvivorIncoming_chart_solution first last hle G L hinit
      Ξ hΞ J hbirth q hq g₀ hzero
  refine ⟨gflow, hslabs, hlast, S, hS, hSzero, hmetric, hgram, ?_⟩
  exact EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivorIncoming_chart_of_initial_fixedHamiltonIveyRegion
    G L hinit gflow hslabs hlast Ξ hΞ J hbirth hr hq hrQ haq hbound hfinal hscalar
    records hfixed hlower htime S (fun t _ => hmetric t)

end Incoming
end ObservedHistory
end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
variable {H : EventData.ObservedHistory.{u}}

namespace ObservedHistory

variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {s : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.riemannNorm_backwardSurvivorIncoming_le_of_scalar_bound_at_time
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (z : H.backwardSurvivorIncomingDomain first last hle G)
    (j₀ : Fin H.eventCount) (hfirst : first ≤ j₀.castSucc) (hj₀ : j₀.succ ≤ last)
    {q Q a₀ τ : ℝ} {C : ℝ≥0} (hQ : 0 < Q) (hqQ : q ≤ Q) (ha₀ : 0 < a₀)
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) z.val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) z.val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) z.val) ^ 2)
    (hfinal : ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t z.val.val →
      |derivWithin (fun v => G.flow.scalar v z.val.val) (Iic t) t| ≤ C * G.flow.scalar t z.val.val ^ 2)
    (hτ : τ ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ))
    (hscalar : (H.event j₀).incoming.flow.scalar τ
      (H.backwardSurvivorMap first last hle j₀.castSucc hfirst (j₀.castSucc_lt_succ.le.trans hj₀) z.val) ≤ Q)
    (hpinch : ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ), τ ≤ t →
        InFixedHamiltonIveyRegion ((H.event j).incoming.flow.metric t) a₀
          (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) z.val))
    (hpinchFinal : ∀ t ∈ Ico (H.time last) s,
      InFixedHamiltonIveyRegion (G.flow.metric t) a₀ z.val.val)
    (htime : 2 * C * (s-τ) * Q ≤ 1) :
    ∀ t ∈ Icc τ s,
      Real.sqrt (normSq0S (gflow t) z 4 (metricRm04At (gflow t) z)) ≤
        2 * Real.sqrt 3 * (Q + max (2 * Q) (Real.exp 4 / a₀)) := by
  let A : BackwardPointTrace H first last hle z.val.val := Classical.choice z.val.property
  have heq (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last) :
      H.backwardSurvivorMap first last hle j hf hl z.val = A.point j hf hl :=
    H.backwardSurvivorMap_eq_point first last hle j hf hl z.val A
  have hscalarA : (H.event j₀).incoming.flow.scalar τ
      (A.point j₀.castSucc hfirst (j₀.castSucc_lt_succ.le.trans hj₀)) ≤ Q := by
    rw [← heq]
    exact hscalar
  have hboundA : ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl)) ^ 2 := by
    intro j hf hl
    simpa only [heq] using hbound j hf hl
  have hlate : ∀ t ∈ Ico (H.time last) s,
      G.riemannNorm t z.val.val ≤ 2 * Real.sqrt 3 * (Q+max (2*Q) (Real.exp 4/a₀)) := by
    intro t ht
    have hs := BackwardPointTrace.scalar_incoming_le_two_mul_of_scalar_bound_at_time G hinit z.val.val A
      j₀ hfirst hj₀ hQ hqQ hboundA hfinal hτ hscalarA ht
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) (by positivity)) hQ.le).trans htime)
    have hr := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion (G.flow.metric t) z.val.val ha₀
      le_rfl (hpinchFinal t ht) hs
    rw [max_eq_left (by positivity : 0 ≤ 2*Q),show 2*Q/2=Q by ring] at hr
    exact hr
  intro t ht
  by_cases hlasttime : H.time last ≤ t
  · rw [hlast t ⟨hlasttime,ht.2⟩,EventData.ObservedHistory.backwardSurvivorIncomingMetric,normSq0S_metricRm04At_localPullMetric]
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · rw [L.extendedMetric_before hlt,Geometry.Neck.rmNormSq_restrictOpen]
      exact hlate t ⟨hlasttime,hlt⟩
    · rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_terminal]
      apply le_of_tendsto (L.tendsto_riemannNorm (H.backwardSurvivorIncomingMap first last hle G z))
      filter_upwards [Ioo_mem_nhdsLT G.lt] with t ht
      exact hlate t ⟨ht.1.le,ht.2⟩
  · have hti : t < H.time last := lt_of_not_ge hlasttime
    have hfirsttime : H.time first ≤ t :=
      ((H.time_strictMono.monotone hfirst).trans hτ.1).trans ht.1
    let tH : Icc (0 : ℝ) H.horizon :=
      ⟨t,(H.time_nonneg first).trans hfirsttime,hti.le.trans (H.time_le_horizon_at last)⟩
    let k := H.activeStage tH
    have hk : k < last := H.time_strictMono.lt_iff_lt.mp ((H.activeStage_time_le tH).trans_lt hti)
    have hf₀ : j₀.castSucc ≤ k := H.le_activeStage tH j₀.castSucc (hτ.1.trans ht.1)
    have hf : first ≤ k := hfirst.trans hf₀
    let j : Fin H.eventCount := ⟨k.val, by have := last.isLt; change k.val < H.eventCount; omega⟩
    have hl : j.succ ≤ last := hk
    have htj : t ∈ Icc (H.time j.castSucc) (H.time j.succ) :=
      ⟨H.activeStage_time_le tH,(H.activeStage_before_next tH (show k.val < H.eventCount from j.isLt)).le⟩
    rw [hslabs j hf hl t htj,Geometry.Neck.rmNormSq_restrictOpen,
      EventData.ObservedHistory.backwardSurvivorSlabMetric,normSq0S_metricRm04At_localPullMetric]
    apply A.extended_riemannNorm_le_of_earlier_scalar_bound_at_time hQ le_rfl ha₀
      j₀ j hfirst (Fin.castSucc_le_castSucc_iff.mp hf₀) (j.castSucc_lt_succ.le.trans hl)
      (fun l hfl hlj u hu hR => hboundA l hfl
        ((Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mp hlj)).trans hl) u hu (hqQ.trans_lt hR))
      hτ hscalarA (H.backwardSurvivorTerminalMap first last hle j hf hl z.val)
    · exact heq j.castSucc hf (j.castSucc_lt_succ.le.trans hl)
    · exact hpinch j hf₀ hl
    · apply le_trans _ htime
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ((H.time_strictMono.monotone hl).trans G.lt.le) _) (by positivity)) hQ.le
    · exact htj
    · exact ht.1

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivorIncoming_chart_of_scalar_bound_at_time
    {E XH X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
    [TopologicalSpace X] [ChartedSpace XH X] [IsManifold I ∞ X] [T2Space X]
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G))
    (hlast : ∀ t ∈ Icc (H.time last) (s),
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
    (hΞ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (j₀ : Fin H.eventCount) (hfirst : first ≤ j₀.castSucc) (hj₀ : j₀.succ ≤ last)
    {r q C₀ a₀ τ : ℝ} {C : ℝ≥0} (hC₀ : 0 < C₀) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hbound : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc,
      ∀ hl : j.succ ≤ last, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      r < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) (Ξ x).val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) (Ξ x).val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) (Ξ x).val) ^ 2)
    (hfinal : ∀ x : X, ∀ t ∈ Ioo (H.time last) s, r < G.flow.scalar t (Ξ x).val.val →
      |derivWithin (fun v => G.flow.scalar v (Ξ x).val.val) (Iic t) t| ≤
        C * G.flow.scalar t (Ξ x).val.val ^ 2)
    (hτ : τ ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ))
    (hscalar : ∀ x, (H.event j₀).incoming.flow.scalar τ
      (H.backwardSurvivorMap first last hle j₀.castSucc hfirst (j₀.castSucc_lt_succ.le.trans hj₀) (Ξ x).val) ≤ C₀ * q)
    (hpinch : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc,
      ∀ hl : j.succ ≤ last, ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ), τ ≤ t →
        InFixedHamiltonIveyRegion ((H.event j).incoming.flow.metric t) a₀
          (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) (Ξ x).val))
    (hpinchFinal : ∀ x : X, ∀ t ∈ Ico (H.time last) s,
      InFixedHamiltonIveyRegion (G.flow.metric t) a₀ (Ξ x).val.val)
    (htime : 2 * C * C₀ * (q * (s - τ)) ≤ 1)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := X))
    (hmetric : ∀ t ∈ Icc (q * (τ - H.time first)) (q * (s - H.time first)), S.metric t =
      localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) :
    ∀ t ∈ Icc (q * (τ - H.time first)) (q * (s - H.time first)), ∀ x : X,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤
        (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2 := by
  intro t ht x
  have ha₀ : 0 < a₀ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have htG : H.time first + t / q ∈ Icc τ s := by
    constructor
    · have := (le_div_iff₀ hq).mpr (show (τ-H.time first)*q ≤ t by nlinarith [ht.1])
      linarith
    · have := (div_le_iff₀ hq).mpr (show t ≤ (s-H.time first)*q by nlinarith [ht.2])
      linarith
  have ht0 : 2 * C * (s-τ) * (C₀*q) ≤ 1 := by nlinarith [htime]
  have hb := EventData.ObservedHistory.riemannNorm_backwardSurvivorIncoming_le_of_scalar_bound_at_time G L hinit
    gflow hslabs hlast (Ξ x) j₀ hfirst hj₀ (mul_pos hC₀ hq) hrQ ha₀ (hbound x) (hfinal x) hτ
    (hscalar x) (hpinch x) (hpinchFinal x) ht0 _ htG
  have hscale : Real.sqrt (normSq0S (scaleMetric q hq (gflow (H.time first + t / q))) (Ξ x) 4
      (metricRm04At (scaleMetric q hq (gflow (H.time first + t / q))) (Ξ x))) =
      Real.sqrt (normSq0S (gflow (H.time first + t / q)) (Ξ x) 4
        (metricRm04At (gflow (H.time first + t / q)) (Ξ x))) / q := by
    convert! CurvatureOperator.Derivatives.curvDerivNorm_scaleMetric
      (gflow (H.time first + t / q)) q hq 0 (Ξ x) using 1
    simp only [pow_zero, mul_one]
    rfl
  have hn : Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) ≤
      2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4)) := by
    change Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x)) ≤ _
    rw [hmetric t ht]
    change CurvatureOperator.Derivatives.curvDerivNorm 0
      (localPullMetric (scaleMetric q hq (gflow (H.time first+t/q))) Ξ hΞ) x ≤ _
    rw [CurvatureOperator.Derivatives.curvDerivNorm_localPullMetric]
    change Real.sqrt (normSq0S (scaleMetric q hq (gflow (H.time first+t/q))) (Ξ x) 4
      (metricRm04At (scaleMetric q hq (gflow (H.time first+t/q))) (Ξ x))) ≤ _
    rw [hscale]
    exact (div_le_div_of_nonneg_right hb hq.le).trans
      (EventData.ObservedHistory.normalized_hamiltonIvey_curvature_bound hq haq)
  exact (Real.sqrt_le_iff.mp hn).2

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivorIncoming_chart_of_scalar_bound_at_time_of_initial_fixedHamiltonIveyRegion
    {E XH X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
    [TopologicalSpace X] [ChartedSpace XH X] [IsManifold I ∞ X] [T2Space X]
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G))
    (hlast : ∀ t ∈ Icc (H.time last) (s),
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
    (hΞ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (j₀ : Fin H.eventCount) (hfirst : first ≤ j₀.castSucc) (hj₀ : j₀.succ ≤ last)
    {r q C₀ a₀ τ : ℝ} {C : ℝ≥0} (hC₀ : 0 < C₀) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hbound : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc,
      ∀ hl : j.succ ≤ last, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      r < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) (Ξ x).val) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) (Ξ x).val)) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) (Ξ x).val) ^ 2)
    (hfinal : ∀ x : X, ∀ t ∈ Ioo (H.time last) s, r < G.flow.scalar t (Ξ x).val.val →
      |derivWithin (fun v => G.flow.scalar v (Ξ x).val.val) (Iic t) t| ≤
        C * G.flow.scalar t (Ξ x).val.val ^ 2)
    (hτ : τ ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ))
    (hscalar : ∀ x, (H.event j₀).incoming.flow.scalar τ
      (H.backwardSurvivorMap first last hle j₀.castSucc hfirst (j₀.castSucc_lt_succ.le.trans hj₀) (Ξ x).val) ≤ C₀ * q)
    {parameters : CutoffParameters}
    (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (htime : 2 * C * C₀ * (q * (s - τ)) ≤ 1)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := X))
    (hmetric : ∀ t ∈ Icc (q * (τ - H.time first)) (q * (s - H.time first)), S.metric t =
      localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) :
    ∀ t ∈ Icc (q * (τ - H.time first)) (q * (s - H.time first)), ∀ x : X,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤
        (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2 := by
  have ha₀ : 0 < a₀ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have hp := H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hlower
  have hstart : H.time last ∈ H.stageDomain last := by
    cases last using Fin.lastCases with
    | last =>
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last] using
        (show H.time (Fin.last H.eventCount) ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon from
          ⟨le_rfl, H.time_le_horizon⟩)
    | cast j =>
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
        (show H.time j.castSucc ∈ Ico (H.time j.castSucc) (H.time j.succ) from
          ⟨le_rfl, H.time_strictMono j.castSucc_lt_succ⟩)
  have hinitHI (x : (H.stage last).Carrier) :
      InFixedHamiltonIveyRegion (H.initialMetric last) (a₀ + H.time last) x ∧
        -3 / (a₀ + H.time last) ≤ metricScalarAt (H.initialMetric last) x := by
    simpa only [H.stageMetric_initial] using hp.1 last (H.time last) hstart x
  have hfuture := G.fixedHamiltonIveyRegion_and_scalar_lower
    (by linarith [H.time_nonneg last] : 0 < a₀ + H.time last)
    (fun x => by rw [hinit]; exact (hinitHI x).1)
    (fun x => by
      change -3 / (a₀ + H.time last) ≤ metricScalarAt (G.flow.metric (H.time last)) x
      rw [hinit]
      exact (hinitHI x).2)
  apply EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivorIncoming_chart_of_scalar_bound_at_time
    G L hinit gflow hslabs hlast Ξ hΞ j₀ hfirst hj₀ hC₀ hq hrQ haq hbound hfinal hτ hscalar _ _ htime S hmetric
  · intro x j hf hl t ht _
    let y := H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) (Ξ x).val
    have ht0 : 0 ≤ t := (H.time_nonneg j.castSucc).trans ht.1
    have hstage : t ∈ H.stageDomain j.castSucc := by
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using ht
    have hregion : InFixedHamiltonIveyRegion ((H.event j).incoming.flow.metric t) (a₀ + t) y := by
      simpa only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc] using (hp.1 j.castSucc t hstage y).1
    apply (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ a₀ y).mpr
    exact fixedHamiltonIveyRegion_antitoneOn ha₀ (by linarith : 0 < a₀ + t) (by linarith)
      ((inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ (a₀ + t) y).mp hregion)
  · intro x t ht
    have ht0 : 0 ≤ t := (H.time_nonneg last).trans ht.1
    have hregion : InFixedHamiltonIveyRegion (G.flow.metric t) (a₀ + t) (Ξ x).val.val := by
      simpa only [show a₀ + H.time last + t - H.time last = a₀ + t by ring] using
        (hfuture t ht (Ξ x).val.val).1
    apply (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ a₀ (Ξ x).val.val).mpr
    exact fixedHamiltonIveyRegion_antitoneOn ha₀ (by linarith : 0 < a₀ + t) (by linarith)
      ((inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ (a₀ + t) (Ξ x).val.val).mp hregion)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivorIncoming_chart_of_terminal_scalar_bound_at_time
    {E XH X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
    [TopologicalSpace X] [ChartedSpace XH X] [IsManifold I ∞ X] [T2Space X]
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
    (hΞ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    {r q C₀ a₀ τ : ℝ} {C : ℝ≥0} (hC₀ : 0 < C₀) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hbound : ∀ x : X, ∀ t ∈ Ioo τ s, r < G.flow.scalar t (Ξ x).val.val →
      |derivWithin (fun v => G.flow.scalar v (Ξ x).val.val) (Iic t) t| ≤
        C * G.flow.scalar t (Ξ x).val.val ^ 2)
    (hτ : τ ∈ Ico (H.time last) s)
    (hscalar : ∀ x, G.flow.scalar τ (Ξ x).val.val ≤ C₀ * q)
    (hpinch : ∀ x : X, ∀ t ∈ Ico τ s,
      InFixedHamiltonIveyRegion (G.flow.metric t) a₀ (Ξ x).val.val)
    (htime : 2 * C * C₀ * (q * (s - τ)) ≤ 1)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := X))
    (hmetric : ∀ t ∈ Icc (q * (τ - H.time first)) (q * (s - H.time first)), S.metric t =
      localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) :
    ∀ t ∈ Icc (q * (τ - H.time first)) (q * (s - H.time first)), ∀ x : X,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤
        (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2 := by
  have ha₀ : 0 < a₀ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  intro t ht x
  have htG : H.time first + t/q ∈ Icc τ s := by
    constructor
    · have := (le_div_iff₀ hq).mpr (show (τ-H.time first)*q ≤ t by nlinarith [ht.1])
      linarith
    · have := (div_le_iff₀ hq).mpr (show t ≤ (s-H.time first)*q by nlinarith [ht.2])
      linarith
  have ht0 : 2 * C * (s-τ) * (C₀*q) ≤ 1 := by nlinarith [htime]
  have hb := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.riemannNorm_extendedMetric_le_of_scalar_bound_at_time
    G L (H.backwardSurvivorIncomingMap first last hle G (Ξ x)) (mul_pos hC₀ hq)
    hrQ ha₀ hτ (hbound x) (hscalar x) (hpinch x) ht0 _ htG
  have hb' : Real.sqrt (normSq0S (gflow (H.time first+t/q)) (Ξ x) 4
      (metricRm04At (gflow (H.time first+t/q)) (Ξ x))) ≤
        2 * Real.sqrt 3 * (C₀*q+max (2*(C₀*q)) (Real.exp 4/a₀)) := by
    rw [hlast _ ⟨hτ.1.trans htG.1,htG.2⟩,EventData.ObservedHistory.backwardSurvivorIncomingMetric,
      normSq0S_metricRm04At_localPullMetric]
    exact hb
  have hscale : Real.sqrt (normSq0S (scaleMetric q hq (gflow (H.time first+t/q))) (Ξ x) 4
      (metricRm04At (scaleMetric q hq (gflow (H.time first+t/q))) (Ξ x))) =
      Real.sqrt (normSq0S (gflow (H.time first+t/q)) (Ξ x) 4
        (metricRm04At (gflow (H.time first+t/q)) (Ξ x))) / q := by
    convert! CurvatureOperator.Derivatives.curvDerivNorm_scaleMetric (gflow (H.time first+t/q)) q hq 0 (Ξ x) using 1
    simp only [pow_zero,mul_one]
    rfl
  have hn : Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) ≤
      2 * Real.sqrt 3 * (C₀+max (2*C₀) (Real.exp 4)) := by
    change Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x)) ≤ _
    rw [hmetric t ht]
    change CurvatureOperator.Derivatives.curvDerivNorm 0
      (localPullMetric (scaleMetric q hq (gflow (H.time first+t/q))) Ξ hΞ) x ≤ _
    rw [CurvatureOperator.Derivatives.curvDerivNorm_localPullMetric]
    change Real.sqrt (normSq0S (scaleMetric q hq (gflow (H.time first+t/q))) (Ξ x) 4
      (metricRm04At (scaleMetric q hq (gflow (H.time first+t/q))) (Ξ x))) ≤ _
    rw [hscale]
    exact (div_le_div_of_nonneg_right hb' hq.le).trans
      (EventData.ObservedHistory.normalized_hamiltonIvey_curvature_bound hq haq)
  exact (Real.sqrt_le_iff.mp hn).2

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivorIncoming_chart_of_terminal_scalar_bound_at_time_of_initial_fixedHamiltonIveyRegion
    {E XH X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
    [TopologicalSpace X] [ChartedSpace XH X] [IsManifold I ∞ X] [T2Space X]
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
    (hΞ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    {r q C₀ a₀ τ : ℝ} {C : ℝ≥0} (hC₀ : 0 < C₀) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hbound : ∀ x : X, ∀ t ∈ Ioo τ s, r < G.flow.scalar t (Ξ x).val.val →
      |derivWithin (fun v => G.flow.scalar v (Ξ x).val.val) (Iic t) t| ≤
        C * G.flow.scalar t (Ξ x).val.val ^ 2)
    (hτ : τ ∈ Ico (H.time last) s)
    (hscalar : ∀ x, G.flow.scalar τ (Ξ x).val.val ≤ C₀ * q)
    {parameters : CutoffParameters}
    (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3/a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (htime : 2 * C * C₀ * (q * (s - τ)) ≤ 1)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := X))
    (hmetric : ∀ t ∈ Icc (q * (τ - H.time first)) (q * (s - H.time first)), S.metric t =
      localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) :
    ∀ t ∈ Icc (q * (τ - H.time first)) (q * (s - H.time first)), ∀ x : X,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤
        (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2 := by
  have ha₀ : 0 < a₀ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have hp := H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed hlower
  have hstart : H.time last ∈ H.stageDomain last := by
    cases last using Fin.lastCases with
    | last =>
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last] using
        (show H.time (Fin.last H.eventCount) ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon from
          ⟨le_rfl,H.time_le_horizon⟩)
    | cast j =>
      simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
        (show H.time j.castSucc ∈ Ico (H.time j.castSucc) (H.time j.succ) from
          ⟨le_rfl,H.time_strictMono j.castSucc_lt_succ⟩)
  have hinitHI (x : (H.stage last).Carrier) :
      InFixedHamiltonIveyRegion (H.initialMetric last) (a₀+H.time last) x ∧
        -3/(a₀+H.time last) ≤ metricScalarAt (H.initialMetric last) x := by
    simpa only [H.stageMetric_initial] using hp.1 last (H.time last) hstart x
  have hfuture := G.fixedHamiltonIveyRegion_and_scalar_lower
    (by linarith [H.time_nonneg last] : 0 < a₀+H.time last)
    (fun x => by rw [hinit]; exact (hinitHI x).1)
    (fun x => by
      change -3/(a₀+H.time last) ≤ metricScalarAt (G.flow.metric (H.time last)) x
      rw [hinit]
      exact (hinitHI x).2)
  apply EventData.ObservedHistory.curvature_bound_normalized_backwardSurvivorIncoming_chart_of_terminal_scalar_bound_at_time
    G L gflow hlast Ξ hΞ hC₀ hq hrQ haq hbound hτ hscalar _ htime S hmetric
  intro x t ht
  have hbefore : t ∈ Ico (H.time last) s := ⟨hτ.1.trans ht.1,ht.2⟩
  have ht0 : 0 ≤ t := (H.time_nonneg last).trans hbefore.1
  have hregion : InFixedHamiltonIveyRegion (G.flow.metric t) (a₀+t) (Ξ x).val.val := by
    simpa only [show a₀+H.time last+t-H.time last = a₀+t by ring] using
      (hfuture t hbefore (Ξ x).val.val).1
  apply (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ a₀ (Ξ x).val.val).mpr
  exact fixedHamiltonIveyRegion_antitoneOn ha₀ (by linarith : 0 < a₀+t) (by linarith)
    ((inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ (a₀+t) (Ξ x).val.val).mp hregion)

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {s τ : ℝ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]

theorem exists_normalized_backwardSurvivorIncoming_chart_solution_curvature_bound_of_scalar_bound_at_time
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (Ψ : X → H.backwardSurvivorDomain first last hle)
    (hΨ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
    {r q C₀ a₀ Kpast : ℝ} {C : ℝ≥0} (hC₀ : 0 < C₀) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hτ : τ ∈ Ico (H.time last) s)
    (hbound : ∀ x : X, ∀ t ∈ Ioo τ s, r < G.flow.scalar t (Ψ x).val →
      |derivWithin (fun v => G.flow.scalar v (Ψ x).val) (Iic t) t| ≤
        C * G.flow.scalar t (Ψ x).val ^ 2)
    (hscalar : ∀ x, G.flow.scalar τ (Ψ x).val ≤ C₀ * q)
    (htime : 2*C*C₀*(q*(s-τ)) ≤ 1)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x) = J x)
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X)
    (hzero : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      g₀.inner x v w = q * (H.initialMetric first).inner (J x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w))
    {parameters : Surgery.Topology.CutoffParameters}
    (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters)
    (hfixed : ∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3/a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (G₀ : (H.stage last).IncomingSlab (H.time last) τ) (L₀ : G₀.TerminalLimitMetric)
    (hsource₀ : ∀ t, G₀.flow.metric t = G.flow.metric t)
    (hterminal₀ : L₀.metric = (G.flow.metric τ).restrictOpen G₀.terminalRegularOpen)
    (Ξ₀ : X → H.backwardSurvivorIncomingDomain first last hle G₀)
    (hΞ₀ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ₀)
    (hprojection₀ : ∀ x, (Ξ₀ x).val = Ψ x)
    (gflow₀ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G₀))
    (hslabs₀ : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow₀ t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G₀))
    (hlast₀ : ∀ t ∈ Icc (H.time last) τ,
      gflow₀ t = H.backwardSurvivorIncomingMetric first last hle G₀ L₀ t)
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X))
    (hmetric₀ : ∀ t ∈ Icc 0 (q*(τ-H.time first)), S₀.metric t =
      localPullMetric (scaleMetric q hq (gflow₀ (H.time first+t/q))) Ξ₀ hΞ₀)
    (hcurv₀ : ∀ t ∈ Icc 0 (q*(τ-H.time first)), ∀ x : X,
      normSq0S (S₀.metric t) x 4 (S₀.rm04 t x) ≤ Kpast) :
    ∃ (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
      (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ),
      (∀ x, (Ξ x).val = Ψ x) ∧
      (∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x).val = J x) ∧
      ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first last hle G)) ∧
        (∀ t ∈ Icc (H.time last) s,
          gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) ∧
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X),
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q*(s-H.time first))
            (by have ht := (H.time_strictMono.monotone hle).trans_lt G.lt; positivity)) ∧ S.metric 0 = g₀ ∧
        (∀ t, S.metric t = localPullMetric (scaleMetric q hq (gflow (H.time first+t/q))) Ξ hΞ) ∧
        (∀ (x : X) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
            (fun z : ℝ × X => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric z.1) x z.2 i j)
            (Icc 0 (q*(s-H.time first)) ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).baseSet)) ∧
        (∀ t ∈ Icc 0 (q*(τ-H.time first)), S.metric t = S₀.metric t) ∧
        ∀ t ∈ Icc 0 (q*(s-H.time first)), ∀ x : X,
          normSq0S (S.metric t) x 4 (S.rm04 t x) ≤
            max Kpast ((2 * Real.sqrt 3 * (C₀+max (2*C₀) (Real.exp 4))) ^ 2) := by
  have hbudget : 2*C*(C₀ * q)*(s-τ) ≤ 1 := by nlinarith [htime]
  obtain ⟨Ξ,hΞ,hprojection,hbirth',gflow,hslabs,hlast,S,hS,hSzero,hmetric,hgram⟩ :=
    H.exists_normalized_backwardSurvivorIncoming_chart_solution_of_scalar_bound_at_time
      first last hle G L hinit Ψ hΨ (mul_pos hC₀ hq) hrQ hτ hbound hscalar hbudget J hbirth q hq g₀ hzero
  have hlate := curvature_bound_normalized_backwardSurvivorIncoming_chart_of_terminal_scalar_bound_at_time_of_initial_fixedHamiltonIveyRegion
    G L hinit gflow hlast Ξ hΞ hC₀ hq hrQ haq
    (fun x => by simpa only [hprojection] using hbound x)
    hτ (fun x => by simpa only [hprojection] using hscalar x)
    records hfixed hlower htime S (fun t _ => hmetric t)
  have hpast : ∀ t ∈ Icc 0 (q*(τ-H.time first)), S.metric t = S₀.metric t := by
    intro t ht
    rw [hmetric, hmetric₀ t ht]
    rw [localPullMetric_scaleMetric,localPullMetric_scaleMetric]
    congr 1
    have htphys : H.time first+t/q ∈ Icc (H.time first) τ := by
      constructor
      · have := div_nonneg ht.1 hq.le
        linarith
      · have := (div_le_iff₀ hq).mpr (show t ≤ (τ-H.time first)*q by nlinarith [ht.2])
        linarith
    exact (H.localPullMetric_backwardSurvivorIncoming_flow_eq_of_source_eq first last hle G₀ L₀ G L
      hτ.2 hsource₀ hterminal₀ gflow₀ gflow hslabs₀ hslabs hlast₀ hlast Ξ₀ Ξ hΞ₀ hΞ
      (fun x => by rw [hprojection₀ x,hprojection x]) htphys).symm
  refine ⟨Ξ,hΞ,hprojection,hbirth',gflow,hslabs,hlast,S,hS,hSzero,hmetric,hgram,hpast,?_⟩
  intro t ht x
  by_cases hbefore : t ≤ q*(τ-H.time first)
  · have hcp := hcurv₀ t ⟨ht.1,hbefore⟩ x
    change normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ _
    rw [hpast t ⟨ht.1,hbefore⟩]
    exact hcp.trans (le_max_left _ _)
  · exact (hlate t ⟨(lt_of_not_ge hbefore).le,ht.2⟩ x).trans (le_max_right _ _)

omit [T2Space X] in
private theorem normSq0S_rm04_le_of_metric_eq
    (g₁ g₂ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) (x : X) {B : ℝ}
    (heq : g₁ = g₂)
    (hB : normSq0S g₂ x 4 (metricRm04At g₂ x) ≤ B) :
    normSq0S g₁ x 4 (metricRm04At g₁ x) ≤ B := by
  cases heq
  exact hB

theorem exists_normalized_backwardSurvivorIncoming_chart_solution_curvature_bound_of_earlier_scalar_bound_at_time
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (Ψ : X → H.backwardSurvivorDomain first last hle)
    (hΨ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
    (j₀ : Fin H.eventCount) (hfirst : first ≤ j₀.castSucc) (hj₀ : j₀.succ ≤ last)
    {r q C₀ a₀ Kpast : ℝ} {C : ℝ≥0} (hC₀ : 0 < C₀) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hτ : τ ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ))
    (hbound : ∀ x : X, ∀ j : Fin H.eventCount, ∀ hf : j₀.castSucc ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      r < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) (Ψ x)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) (Ψ x))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf) (j.castSucc_lt_succ.le.trans hl) (Ψ x)) ^ 2)
    (hfinal : ∀ x : X, ∀ t ∈ Ioo (H.time last) s, r < G.flow.scalar t (Ψ x).val →
      |derivWithin (fun v => G.flow.scalar v (Ψ x).val) (Iic t) t| ≤
        C * G.flow.scalar t (Ψ x).val ^ 2)
    (hscalar : ∀ x, (H.event j₀).incoming.flow.scalar τ
      (H.backwardSurvivorMap first last hle j₀.castSucc hfirst (j₀.castSucc_lt_succ.le.trans hj₀) (Ψ x)) ≤ C₀ * q)
    (htime : 2*C*C₀*(q*(s-τ)) ≤ 1)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x) = J x)
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X)
    (hzero : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      g₀.inner x v w = q * (H.initialMetric first).inner (J x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w))
    {parameters : Surgery.Topology.CutoffParameters}
    (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters)
    (hfixed : ∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3/a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (G₀ : (H.stage j₀.castSucc).IncomingSlab (H.time j₀.castSucc) τ) (L₀ : G₀.TerminalLimitMetric)
    (hsource₀ : ∀ t, G₀.flow.metric t = (H.event j₀).incoming.flow.metric t)
    (hterminal₀ : L₀.metric = ((H.event j₀).incoming.flow.metric τ).restrictOpen G₀.terminalRegularOpen)
    (Ξ₀ : X → H.backwardSurvivorIncomingDomain first j₀.castSucc hfirst G₀)
    (hΞ₀ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ₀)
    (hbirth₀ : ∀ x, H.backwardSurvivorMap first j₀.castSucc hfirst first le_rfl hfirst (Ξ₀ x).val = J x)
    (gflow₀ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first j₀.castSucc hfirst G₀))
    (hslabs₀ : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ j₀.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow₀ t = (H.backwardSurvivorSlabMetric first j₀.castSucc hfirst j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first j₀.castSucc hfirst G₀))
    (hlast₀ : ∀ t ∈ Icc (H.time j₀.castSucc) τ,
      gflow₀ t = H.backwardSurvivorIncomingMetric first j₀.castSucc hfirst G₀ L₀ t)
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X))
    (hmetric₀ : ∀ t ∈ Icc 0 (q*(τ-H.time first)), S₀.metric t =
      localPullMetric (scaleMetric q hq (gflow₀ (H.time first+t/q))) Ξ₀ hΞ₀)
    (hcurv₀ : ∀ t ∈ Icc 0 (q*(τ-H.time first)), ∀ x : X,
      normSq0S (S₀.metric t) x 4 (S₀.rm04 t x) ≤ Kpast) :
    ∃ (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
      (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ),
      (∀ x, (Ξ x).val = Ψ x) ∧
      (∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x).val = J x) ∧
      ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first last hle G)) ∧
        (∀ t ∈ Icc (H.time last) s,
          gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) ∧
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X),
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q*(s-H.time first))
            (by have ht := (H.time_strictMono.monotone hle).trans_lt G.lt; positivity)) ∧ S.metric 0 = g₀ ∧
        (∀ t, S.metric t = localPullMetric (scaleMetric q hq (gflow (H.time first+t/q))) Ξ hΞ) ∧
        (∀ (x : X) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
            (fun z : ℝ × X => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric z.1) x z.2 i j)
            (Icc 0 (q*(s-H.time first)) ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).baseSet)) ∧
        (∀ t ∈ Icc 0 (q*(τ-H.time first)), S.metric t = S₀.metric t) ∧
        ∀ t ∈ Icc 0 (q*(s-H.time first)), ∀ x : X,
          normSq0S (S.metric t) x 4 (S.rm04 t x) ≤
            max Kpast ((2 * Real.sqrt 3 * (C₀+max (2*C₀) (Real.exp 4))) ^ 2) := by
  obtain ⟨Ξ,hΞ,hprojection⟩ :=
    H.exists_backwardSurvivorIncoming_chart_of_earlier_scalar_bound_at_time first last hle G hinit
      Ψ hΨ j₀ hfirst hj₀ (mul_pos hC₀ hq) hrQ hbound hfinal hτ hscalar (by simpa only [mul_assoc, mul_left_comm, mul_comm] using htime)
  have hbirth' : ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x).val = J x := by
    intro x
    rw [hprojection x]
    exact hbirth x
  obtain ⟨gflow,hslabs,hlast,S,hS,hSzero,hmetric,hgram⟩ :=
    H.exists_normalized_backwardSurvivorIncoming_chart_solution first last hle G L hinit Ξ hΞ
      J hbirth' q hq g₀ hzero
  have hlate := curvature_bound_normalized_backwardSurvivorIncoming_chart_of_scalar_bound_at_time_of_initial_fixedHamiltonIveyRegion
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X := X)
    G L hinit gflow hslabs hlast Ξ hΞ j₀ hfirst hj₀ hC₀ hq hrQ haq
    (fun x => by simpa only [hprojection] using hbound x)
    (fun x => by simpa only [hprojection] using hfinal x)
    hτ (fun x => by simpa only [hprojection] using hscalar x)
    records hfixed hlower htime S (fun t _ => hmetric t)
  have hpast : ∀ t ∈ Icc 0 (q*(τ-H.time first)), S.metric t = S₀.metric t := by
    intro t ht
    have htphys : H.time first+t/q ∈ Icc (H.time first) τ := by
      constructor
      · exact le_add_of_nonneg_right (div_nonneg ht.1 hq.le)
      · calc
          H.time first+t/q ≤ H.time first+(τ-H.time first) :=
            add_le_add le_rfl ((div_le_iff₀ hq).mpr (by simpa only [mul_comm] using ht.2))
          _ = τ := (add_comm _ _).trans (sub_add_cancel _ _)
    have hflow := (H.localPullMetric_backwardSurvivorIncoming_flow_eq_of_earlier_source_eq first last hle G
      j₀ hfirst hj₀ G₀ L₀ hsource₀ hterminal₀ hτ.2 gflow₀ gflow hslabs₀ hslabs hlast₀
      Ξ₀ Ξ hΞ₀ hΞ (fun x => (hbirth₀ x).trans (hbirth' x).symm) htphys).symm
    have hscaled :
        localPullMetric (scaleMetric q hq (gflow (H.time first+t/q))) Ξ hΞ =
          localPullMetric (scaleMetric q hq (gflow₀ (H.time first+t/q))) Ξ₀ hΞ₀ := by
      simpa only [localPullMetric_scaleMetric] using
        congrArg (fun g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X => scaleMetric q hq g) hflow
    exact (hmetric t).trans (hscaled.trans (hmetric₀ t ht).symm)
  refine ⟨Ξ,hΞ,hprojection,hbirth',gflow,hslabs,hlast,S,hS,hSzero,hmetric,hgram,hpast,?_⟩
  intro t ht x
  by_cases hbefore : t ≤ q*(τ-H.time first)
  · have hcp := hcurv₀ t ⟨ht.1,hbefore⟩ x
    exact normSq0S_rm04_le_of_metric_eq (S.metric t) (S₀.metric t) x
      (hpast t ⟨ht.1,hbefore⟩) (hcp.trans (le_max_left _ _))
  · exact (hlate t ⟨(lt_of_not_ge hbefore).le,ht.2⟩ x).trans (le_max_right _ _)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {s τ : ℝ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]

theorem exists_normalized_backwardSurvivorIncoming_embedding_solution_curvature_bound_of_scalar_bound_at_time
    (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (Ψ : X → H.backwardSurvivorDomain first last hle)
    (hΨ : IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
    {r q C₀ a₀ Kpast : ℝ} {C : ℝ≥0} (hC₀ : 0 < C₀) (hq : 0 < q) (hrQ : r ≤ C₀ * q)
    (haq : 1 ≤ a₀ * q)
    (hτ : τ ∈ Ico (H.time last) s)
    (hbound : ∀ x : X, ∀ t ∈ Ioo τ s, r < G.flow.scalar t (Ψ x).val →
      |derivWithin (fun v => G.flow.scalar v (Ψ x).val) (Iic t) t| ≤
        C * G.flow.scalar t (Ψ x).val ^ 2)
    (hscalar : ∀ x, G.flow.scalar τ (Ψ x).val ≤ C₀ * q)
    (htime : 2*C*C₀*(q*(s-τ)) ≤ 1)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x) = J x)
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X)
    (hzero : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      g₀.inner x v w = q * (H.initialMetric first).inner (J x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w))
    {parameters : Surgery.Topology.CutoffParameters}
    (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters)
    (hfixed : ∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x)
    (hlower : ∀ x, -3/a₀ ≤ metricScalarAt (H.initialMetric 0) x)
    (G₀ : (H.stage last).IncomingSlab (H.time last) τ) (L₀ : G₀.TerminalLimitMetric)
    (hsource₀ : ∀ t, G₀.flow.metric t = G.flow.metric t)
    (hterminal₀ : L₀.metric = (G.flow.metric τ).restrictOpen G₀.terminalRegularOpen)
    (Ξ₀ : X → H.backwardSurvivorIncomingDomain first last hle G₀)
    (hΞ₀ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ₀)
    (hprojection₀ : ∀ x, (Ξ₀ x).val = Ψ x)
    (gflow₀ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G₀))
    (hslabs₀ : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow₀ t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G₀))
    (hlast₀ : ∀ t ∈ Icc (H.time last) τ,
      gflow₀ t = H.backwardSurvivorIncomingMetric first last hle G₀ L₀ t)
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X))
    (hmetric₀ : ∀ t ∈ Icc 0 (q*(τ-H.time first)), S₀.metric t =
      localPullMetric (scaleMetric q hq (gflow₀ (H.time first+t/q))) Ξ₀ hΞ₀)
    (hcurv₀ : ∀ t ∈ Icc 0 (q*(τ-H.time first)), ∀ x : X,
      normSq0S (S₀.metric t) x 4 (S₀.rm04 t x) ≤ Kpast) :
    ∃ (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
      (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ ∧
      (∀ (p : G.terminalRegularOpen) (A : Surgery.Topology.BackwardPointTrace H first last hle p.val)
        (z : X), J z = A.point first le_rfl hle →
          H.backwardSurvivorIncomingMap first last hle G (Ξ z) = p) ∧
      (∀ x, (Ξ x).val = Ψ x) ∧
      (∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x).val = J x) ∧
      ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first last hle G)) ∧
        (∀ t ∈ Icc (H.time last) s,
          gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) ∧
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X),
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q*(s-H.time first))
            (by have ht := (H.time_strictMono.monotone hle).trans_lt G.lt; positivity)) ∧ S.metric 0 = g₀ ∧
        (∀ t, S.metric t = localPullMetric (scaleMetric q hq (gflow (H.time first+t/q))) Ξ hΞ) ∧
        (∀ (x : X) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
            (fun z : ℝ × X => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric z.1) x z.2 i j)
            (Icc 0 (q*(s-H.time first)) ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).baseSet)) ∧
        (∀ t ∈ Icc 0 (q*(τ-H.time first)), S.metric t = S₀.metric t) ∧
        ∀ t ∈ Icc 0 (q*(s-H.time first)), ∀ x : X,
          normSq0S (S.metric t) x 4 (S.rm04 t x) ≤
            max Kpast ((2 * Real.sqrt 3 * (C₀+max (2*C₀) (Real.exp 4))) ^ 2) := by
  have hΨloc : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Ψ
      hΨ.contMDiff (fun x => (hΨ.isImmersion.isImmersionAt x).mfderiv_injective (by simp)) rfl
  obtain ⟨Ξ, hΞ, hprojection, hbirth', hrest⟩ :=
    exists_normalized_backwardSurvivorIncoming_chart_solution_curvature_bound_of_scalar_bound_at_time
      G L hinit Ψ hΨloc hC₀ hq hrQ haq hτ hbound hscalar htime J hbirth g₀ hzero
      records hfixed hlower G₀ L₀ hsource₀ hterminal₀ Ξ₀ hΞ₀ hprojection₀
      gflow₀ hslabs₀ hlast₀ S₀ hmetric₀ hcurv₀
  have hinj : Function.Injective Ξ := by
    intro x y hxy
    apply hΨ.isEmbedding.injective
    exact (hprojection x).symm.trans ((congrArg Subtype.val hxy).trans (hprojection y))
  have hemb : IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      hΞ hinj
  refine ⟨Ξ, hΞ, hemb, ?_, hprojection, hbirth', hrest⟩
  intro p A z hz
  exact H.backwardSurvivorIncomingMap_eq_of_initial_point_eq first last hle G
    J Ξ hbirth' p A z hz

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end HistorySurvivorInitialCurvatureSource

section DeepRecordSource

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def GeometricCutoffRecord.DeepNecks {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : CutoffParameters} (θ : ℝ) (G : GeometricCutoffRecord H i p) : Prop :=
  ∀ α : (H.event i).transition.trace.tubes.Index,
    Nonempty (IncomingBackwardNeckDeep H i (G.neck α) (G.nominalRadius ⟨α⟩) θ)

theorem recordHypFar_iff_deepNecks {θ : ℝ} {H : RetainedCoreHistory.{u}}
    {p : CutoffParameters}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p} :
    RecordHypFar θ H records ↔
      (∀ i, (records i).DeepNecks θ) ∧ RadialWindows H records :=
  Iff.rfl

theorem GeometricCutoffRecord.nominalRadius_eq_of_scale {H : EventData.ObservedHistory.{u}}
    {i : Fin H.eventCount} {p : CutoffParameters} (G : GeometricCutoffRecord H i p) {Q : ℝ}
    (α : (H.event i).transition.trace.tubes.Index) (hscale : (G.neck α).scale = Q) :
    G.nominalRadius ⟨α⟩ = Real.sqrt Q⁻¹ := by
  have h := G.scale_eq α
  rw [hscale] at h
  rw [h, inv_inv, Real.sqrt_sq (G.nominal_pos _).le]

private theorem deepNecks_of_neck_heq_aux {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {θ r δ : ℝ} {k : ℕ} {d : (H.event i).transition.trace.tubes.Index → ℝ}
    {o : (H.event i).transition.trace.tubes.Index → ℕ}
    (F : ∀ α, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric (d α) (o α))
    (N : (H.event i).transition.trace.tubes.Index →
      DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k)
    (hd : d = fun _ => δ) (ho : o = fun _ => k) (hF : HEq F N)
    (α : (H.event i).transition.trace.tubes.Index)
    (hD : Nonempty (IncomingBackwardNeckDeep H i (N α) r θ)) :
    Nonempty (IncomingBackwardNeckDeep H i (F α) r θ) := by
  subst hd ho
  cases eq_of_heq hF
  exact hD

theorem GeometricCutoffRecord.deepNecks_of_neck_heq {H : EventData.ObservedHistory.{u}}
    {i : Fin H.eventCount} {p : CutoffParameters} {θ δ Q : ℝ} {k : ℕ}
    (G : GeometricCutoffRecord H i p)
    (Nrecord : (H.event i).transition.trace.tubes.Index →
      DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k)
    (hδ : G.delta = fun _ => δ) (hk : G.order = fun _ => k) (hN : HEq G.neck Nrecord)
    (hscale : ∀ α, (G.neck α).scale = Q)
    (hD : ∀ α, Nonempty (IncomingBackwardNeckDeep H i (Nrecord α) (Real.sqrt Q⁻¹) θ)) :
    G.DeepNecks θ := by
  intro α
  rw [G.nominalRadius_eq_of_scale α (hscale α)]
  exact deepNecks_of_neck_heq_aux G.neck Nrecord hδ hk hN α (hD α)

private theorem deepNecks_of_family_heq_aux
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : EventData.MetricCutCapEvent P Q a s} {E' : EventData.MetricCutCapEvent P' Q' a' s'}
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E)
    {d : E.transition.trace.tubes.Index → ℝ} {o : E.transition.trace.tubes.Index → ℕ}
    {d' : E'.transition.trace.tubes.Index → ℝ} {o' : E'.transition.trace.tubes.Index → ℕ}
    (nom : Nonempty E.transition.trace.tubes.Index → ℝ)
    (nom' : Nonempty E'.transition.trace.tubes.Index → ℝ)
    (F : ∀ α, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric (d α) (o α))
    (F' : ∀ α, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E'.terminal.metric (d' α) (o' α))
    (hnom : HEq nom' nom) (hd : HEq d' d) (ho : HEq o' o) (hF : HEq F' F)
    (M : ∀ {δ : ℝ} {k : ℕ}, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric δ k → ℝ → Prop)
    (M' : ∀ {δ : ℝ} {k : ℕ}, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E'.terminal.metric δ k → ℝ → Prop)
    (T : ∀ {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric δ k)
      (N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E'.terminal.metric δ k) (r : ℝ), HEq N' N → M N r → M' N' r)
    (h : ∀ α, M (F α) (nom ⟨α⟩)) : ∀ α', M' (F' α') (nom' ⟨α'⟩) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  cases eq_of_heq hd
  cases eq_of_heq ho
  cases eq_of_heq hF
  cases eq_of_heq hnom
  exact fun α => T (F α) (F α) _ HEq.rfl (h α)

theorem GeometricCutoffRecord.deepNecks_of_heq {H : EventData.ObservedHistory.{u}}
    {i : Fin H.eventCount} {θ : ℝ} {p p' : CutoffParameters}
    (G : GeometricCutoffRecord H i p) (R : GeometricCutoffRecord H i p')
    (hnom : HEq R.nominalRadius G.nominalRadius) (hd : HEq R.delta G.delta)
    (ho : HEq R.order G.order) (hN : HEq R.neck G.neck) (h : G.DeepNecks θ) :
    R.DeepNecks θ :=
  deepNecks_of_family_heq_aux rfl rfl rfl rfl HEq.rfl G.nominalRadius R.nominalRadius G.neck
    R.neck hnom hd ho hN (fun N r => Nonempty (IncomingBackwardNeckDeep H i N r θ))
    (fun N r => Nonempty (IncomingBackwardNeckDeep H i N r θ))
    (fun N N' _ hN' hD => by cases eq_of_heq hN'; exact hD) h

theorem GeometricCutoffRecord.deepNecks_appendEvent_castSucc
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {θ : ℝ} {p p' : CutoffParameters} (i : Fin H.eventCount)
    (old : GeometricCutoffRecord H.toHistory i p)
    (R : GeometricCutoffRecord (H.appendEvent hs E hinit).toHistory i.castSucc p')
    (hnom : HEq R.nominalRadius old.nominalRadius) (hd : HEq R.delta old.delta)
    (ho : HEq R.order old.order) (hN : HEq R.neck old.neck)
    (h : old.DeepNecks θ) : R.DeepNecks θ := by
  have hE : HEq ((H.appendEvent hs E hinit).toHistory.event i.castSucc)
      (H.toHistory.event i) := by
    change HEq ((H.extendCoreEventFamily E i.castSucc).toMetricCutCapEvent)
      (H.toHistory.event i)
    exact (heq_of_eq (H.extendCoreEventFamily_toMetricCutCapEvent E i.castSucc)).trans
      (H.toHistory.appendEvent_event_castSucc_heq hs E.toMetricCutCapEvent hinit i)
  exact deepNecks_of_family_heq_aux
    (H.appendEvent_stage_castSucc hs E hinit i.castSucc)
    (H.appendEvent_stage_castSucc hs E hinit i.succ)
    (H.appendEvent_time_castSucc hs E hinit i.castSucc)
    (H.appendEvent_time_castSucc hs E hinit i.succ) hE
    old.nominalRadius R.nominalRadius old.neck R.neck hnom hd ho hN
    (fun N r => Nonempty (IncomingBackwardNeckDeep H.toHistory i N r θ))
    (fun N' r => Nonempty (IncomingBackwardNeckDeep (H.appendEvent hs E hinit).toHistory
      i.castSucc N' r θ))
    (fun _ _ _ hN' hD => hD.map (IncomingBackwardNeckDeep.appendEvent H hs E hinit hN'))
    h

theorem RecordHypFar.appendEvent_family
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {θ : ℝ} {p q p' : CutoffParameters}
    (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (new : GeometricCutoffRecord (H.appendEvent hs E hinit).toHistory (Fin.last H.eventCount) q)
    (records : ∀ i : Fin (H.appendEvent hs E hinit).eventCount,
      GeometricCutoffRecord (H.appendEvent hs E hinit).toHistory i p')
    (hOld : ∀ i : Fin H.eventCount,
      HEq (records i.castSucc).nominalRadius (old i).nominalRadius ∧
      HEq (records i.castSucc).delta (old i).delta ∧
      HEq (records i.castSucc).order (old i).order ∧
      HEq (records i.castSucc).neck (old i).neck ∧
      HEq (records i.castSucc).static (old i).static)
    (hNewNominal : HEq (records (Fin.last H.eventCount)).nominalRadius new.nominalRadius)
    (hNewDelta : HEq (records (Fin.last H.eventCount)).delta new.delta)
    (hNewOrder : HEq (records (Fin.last H.eventCount)).order new.order)
    (hNewNeck : HEq (records (Fin.last H.eventCount)).neck new.neck)
    (hold : ∀ i, (old i).DeepNecks θ) (hnew : new.DeepNecks θ)
    (hradial : RadialWindows (H.appendEvent hs E hinit) records) :
    RecordHypFar θ (H.appendEvent hs E hinit) records := by
  refine ⟨fun i => ?_, hradial⟩
  cases i using Fin.lastCases with
  | last =>
    exact new.deepNecks_of_heq _ hNewNominal hNewDelta hNewOrder hNewNeck hnew
  | cast i =>
    exact GeometricCutoffRecord.deepNecks_appendEvent_castSucc H hs E hinit i (old i) _
      (hOld i).1 (hOld i).2.1 (hOld i).2.2.1 (hOld i).2.2.2.1 (hold i)

theorem GeometricCutoffRecord.deepNecks_extendHorizon {H : RetainedCoreHistory.{u}}
    (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {i : Fin H.eventCount} {p : CutoffParameters} {θ : ℝ}
    (R : GeometricCutoffRecord H.toHistory i p) (h : R.DeepNecks θ) :
    (GeometricCutoffRecord.extendHorizon T hT S hS R).DeepNecks θ := by
  intro α
  obtain ⟨D⟩ := h α
  exact ⟨IncomingBackwardNeckDeep.ofInitialEmbedding
    (H := H.toHistory) (J := (H.extendHorizon T hT S hS).toHistory) le_rfl (fun _ => rfl)
    (fun _ => rfl)
    (fun _ => HEq.rfl) HEq.rfl D⟩

theorem RecordHypFar.extendHorizon {H : RetainedCoreHistory.{u}}
    (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {p : CutoffParameters} {θ : ℝ}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    (h : RecordHypFar θ H records) :
    RecordHypFar θ (H.extendHorizon T hT S hS)
      (fun i => GeometricCutoffRecord.extendHorizon T hT S hS (records i)) :=
  ⟨fun i => (records i).deepNecks_extendHorizon T hT S hS (h.1 i), h.2⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end DeepRecordSource

section HistoricalIncomingScalarDerivativeSource

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private local instance {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)}
    {hle : first ≤ last} {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
    (K : Set G.terminalRegularOpen) :
    SigmaCompactSpace (H.backwardSurvivorIncomingFootprint first last hle G K) := by
  let _ : SigmaCompactSpace (H.backwardSurvivorDomain first last hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorDomain first last hle).isOpen)
  let _ : SigmaCompactSpace (H.backwardSurvivorIncomingDomain first last hle G) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorIncomingDomain first last hle G).isOpen)
  exact isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K).isOpen)

private theorem exists_old_event_of_mem_Ioo_not_mem_range
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1))
    {t : ℝ} (ht : t ∈ Ioo (H.time first) (H.time last))
    (hne : t ∉ Set.range H.time) :
    ∃ j : Fin H.eventCount, first ≤ j.castSucc ∧ j.succ ≤ last ∧
      t ∈ Ioo (H.time j.castSucc) (H.time j.succ) := by
  have hfirst_lt_last : first < last :=
    H.time_strictMono.lt_iff_lt.mp (ht.1.trans ht.2)
  have hlast : last ≠ 0 := by
    intro h
    have hval := Fin.lt_def.mp hfirst_lt_last
    rw [h] at hval
    exact Nat.not_lt_zero first.val hval
  let i : Fin H.eventCount := last.pred hlast
  have hi : i.succ = last := Fin.succ_pred last hlast
  have hfirst_le_i : first ≤ i.castSucc := by
    rcases Fin.succ_le_or_le_castSucc first i with h | h
    · have htle : H.time i.succ ≤ H.time first := H.time_strictMono.monotone h
      rw [hi] at htle
      linarith [ht.1, ht.2, htle]
    · exact h
  have ht' : t ∈ Ioo (H.time first) (H.time i.succ) := by
    simpa only [hi] using ht
  obtain ⟨j, hfj, hji, hjx⟩ :=
    DifferentialGeometry.Topology.exists_fin_succ_between_of_strictMono
      hfirst_le_i ht' hne
  refine ⟨j, hfj, ?_, hjx⟩
  have hsucc_le : j.succ ≤ i.succ :=
    Fin.le_def.mpr (Nat.succ_le_succ (Fin.le_def.mp hji))
  exact hsucc_le.trans_eq hi

private theorem metricScalarAt_backwardSurvivorIncomingFootprint_old_slab
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
    (K : Set G.terminalRegularOpen)
    [hDomain : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (H.backwardSurvivorDomain first last hle)]
    [hIncoming : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (H.backwardSurvivorIncomingDomain first last hle G)]
    [hFootprint : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1
      (H.backwardSurvivorIncomingFootprint first last hle G K)]
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    [hOld : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (H.stage j.castSucc).Carrier]
    {t : ℝ} (ht : t < H.time j.succ)
    (z : H.backwardSurvivorIncomingFootprint first last hle G K) :
    metricScalarAt
        (((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K)) z =
      (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first last hle j.castSucc hf
          (j.castSucc_lt_succ.le.trans hl) z.val.val) := by
  rw [RicciRestriction.metricScalarAt_restrictOpen,
    RicciRestriction.metricScalarAt_restrictOpen,
    backwardSurvivorSlabMetric, metricScalarAt_localPull,
    (H.event j).terminal.extendedMetric_before ht,
    RicciRestriction.metricScalarAt_restrictOpen]
  rfl

private theorem metricScalarAt_backwardSurvivorIncomingFootprint_incoming_slab
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    [hIncoming : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (H.backwardSurvivorIncomingDomain first last hle G)]
    [hFootprint : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1
      (H.backwardSurvivorIncomingFootprint first last hle G K)]
    [hLast : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (H.stage last).Carrier]
    {t : ℝ} (ht : t < s)
    (z : H.backwardSurvivorIncomingFootprint first last hle G K) :
    metricScalarAt
        ((H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K)) z =
      G.flow.scalar t
        (H.backwardSurvivorIncomingFootprintMap first last hle G K z).val := by
  rw [RicciRestriction.metricScalarAt_restrictOpen,
    backwardSurvivorIncomingMetric, metricScalarAt_localPull,
    L.extendedMetric_before ht, RicciRestriction.metricScalarAt_restrictOpen]
  rfl

variable {E J M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace J] {I : ModelWithCorners ℝ E J}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace J M]
  [IsManifold I ∞ M] [T2Space M]

private theorem scalar_eq_of_parabolic_backwardSurvivorIncomingFootprint_metric
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
    (K : Set G.terminalRegularOpen)
    [hFootprint : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1
      (H.backwardSurvivorIncomingFootprint first last hle G K)]
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (Phi : M → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {Q a : ℝ} (hQ : 0 < Q)
    (hmetric : S.metric a =
      localPullMetric (scaleMetric Q hQ (gflow (s + a / Q))) Phi hPhi)
    (x : M) :
    S.scalar a x = Q⁻¹ * metricScalarAt (gflow (s + a / Q)) (Phi x) := by
  change metricScalarAt (S.metric a) x = _
  rw [hmetric, metricScalarAt_localPull, metricScalarAt_scaleMetric]

theorem abs_derivWithin_scalar_parabolic_backwardSurvivorIncomingFootprint_le
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    (Phi : M → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {Q θ q : ℝ} {C : ℝ≥0} (hQ : 0 < Q)
    (hmetric : ∀ v ∈ Icc (-θ) 0, S.metric v =
      localPullMetric (scaleMetric Q hQ (gflow (s + v / Q))) Phi hPhi)
    (hS : IsSolutionOn S D) (hcarrier : Ioo (-θ) 0 ⊆ D.carrier)
    (hstart : H.time first ≤ s - θ / Q)
    (hbound : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hfinal : ∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
      q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    {v : ℝ} (hv : v ∈ Ioo (-θ) 0) (x : M) (hhigh : q / Q < S.scalar v x) :
    |derivWithin (fun w => S.scalar w x) (Iic v) v| ≤ C * S.scalar v x ^ 2 := by
  have hDomainManifold : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (H.backwardSurvivorDomain first last hle) :=
    inferInstance
  have hIncomingManifold :
      IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (H.backwardSurvivorIncomingDomain first last hle G) :=
    inferInstance
  have hFootprintManifold :
      IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (H.backwardSurvivorIncomingFootprint first last hle G K) :=
    inferInstance
  let A : Set ℝ := (fun t => Q * (t - s)) '' Set.range H.time
  have hA : A.Finite := (Set.finite_range H.time).image _
  have hdiff (w : ℝ) (hw : w ∈ Ioo (-θ) 0) :
      DifferentiableAt ℝ (fun a => S.scalar a x) w :=
    (hS.scalarTime hw hcarrier x).differentiableAt (Ioo_mem_nhds hw.1 hw.2)
  have hderiv (w : ℝ) (hw : w ∈ Ioo (-θ) 0) :
      derivWithin (fun a => S.scalar a x) (Iic w) w = deriv (fun a => S.scalar a x) w :=
    (hdiff w hw).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic w)
  rw [hderiv v hv]
  apply DifferentialGeometry.Analysis.abs_deriv_le_quadratic_of_finite_exception
    hA hdiff ?_ v hv hhigh
  intro w hw hwA hwhigh
  have hphysical : s + w / Q ∈ Ioo (H.time first) s := by
    have hlo := div_lt_div_of_pos_right hw.1 hQ
    have hhi := div_neg_of_neg_of_pos hw.2 hQ
    simp only [neg_div] at hlo
    exact ⟨hstart.trans_lt (by
      simpa only [sub_eq_add_neg] using add_lt_add_of_le_of_lt (le_refl s) hlo),
      by simpa only [add_zero] using add_lt_add_of_le_of_lt (le_refl s) hhi⟩
  have hnot : s + w / Q ∉ Set.range H.time := by
    intro ht
    apply hwA
    refine ⟨s + w / Q, ht, ?_⟩
    dsimp only
    rw [add_sub_cancel_left, mul_comm, div_mul_cancel₀ _ hQ.ne']
  have hscalar (a : ℝ) (ha : a ∈ Ioo (-θ) 0) :=
    scalar_eq_of_parabolic_backwardSurvivorIncomingFootprint_metric
      (hFootprint := hFootprintManifold)
      H first last hle G K gflow Phi hPhi S hQ (hmetric a ⟨ha.1.le, ha.2.le⟩) x
  have htime : ContinuousAt (fun a : ℝ => s + a / Q) w :=
    continuousAt_const.add (continuousAt_id.div_const Q)
  rw [← hderiv w hw]
  by_cases hlt : s + w / Q < H.time last
  · obtain ⟨j, hf, hl, ht⟩ := exists_old_event_of_mem_Ioo_not_mem_range H first last
      ⟨hphysical.1, hlt⟩ hnot
    let y : (H.stage j.castSucc).Carrier := H.backwardSurvivorMap first last hle j.castSucc hf
      (j.castSucc_lt_succ.le.trans hl) (Phi x).val.val
    let r : ℝ → ℝ := fun t => (H.event j).incoming.flow.scalar t y
    have heq : (fun a => S.scalar a x) =ᶠ[𝓝 w] (fun a => Q⁻¹ * r (s + a / Q)) := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2,
        htime.eventually (Ioo_mem_nhds ht.1 ht.2)] with a ha hta
      rw [hscalar a ha, hslabs j hf hl _ ⟨hta.1.le, hta.2.le⟩]
      exact congrArg (fun z : ℝ => Q⁻¹ * z)
        (metricScalarAt_backwardSurvivorIncomingFootprint_old_slab
          (hDomain := hDomainManifold) (hIncoming := hIncomingManifold)
          (hFootprint := hFootprintManifold)
          H first last hle G K j hf hl hta.2 (Phi x))
    have hdr : DifferentiableWithinAt ℝ r (Iic (s + w / Q)) (s + w / Q) :=
      ((H.event j).incoming.equation.scalarTime ht Ioo_subset_Ico_self y).differentiableAt
        (Ioo_mem_nhds ht.1 ht.2) |>.differentiableWithinAt
    rw [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds]
    apply DifferentialGeometry.Analysis.abs_derivWithin_comp_affine_le_sq hQ hdr
      (hbound j hf hl y _ ht)
    rwa [← heq.eq_of_nhds]
  · have ht : s + w / Q ∈ Ioo (H.time last) s := by
      refine ⟨lt_of_le_of_ne (not_lt.mp hlt) ?_, hphysical.2⟩
      intro he
      exact hnot ⟨last, he⟩
    let y : (H.stage last).Carrier :=
      (H.backwardSurvivorIncomingFootprintMap first last hle G K (Phi x)).val
    let r : ℝ → ℝ := fun t => G.flow.scalar t y
    have heq : (fun a => S.scalar a x) =ᶠ[𝓝 w] (fun a => Q⁻¹ * r (s + a / Q)) := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2,
        htime.eventually (Ioo_mem_nhds ht.1 ht.2)] with a ha hta
      rw [hscalar a ha, hlast _ ⟨hta.1.le, hta.2.le⟩]
      exact congrArg (fun z : ℝ => Q⁻¹ * z)
        (metricScalarAt_backwardSurvivorIncomingFootprint_incoming_slab
          (hIncoming := hIncomingManifold) (hFootprint := hFootprintManifold)
          H first last hle G L K hta.2 (Phi x))
    have hdr : DifferentiableWithinAt ℝ r (Iic (s + w / Q)) (s + w / Q) :=
      (G.equation.scalarTime ht Ioo_subset_Ico_self y).differentiableAt
        (Ioo_mem_nhds ht.1 ht.2) |>.differentiableWithinAt
    rw [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds]
    apply DifferentialGeometry.Analysis.abs_derivWithin_comp_affine_le_sq hQ hdr (hfinal y _ ht)
    rwa [← heq.eq_of_nhds]

variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
  (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorIncomingDomain first last hle G))

theorem scalar_eventually_eq_backwardSurvivorIncomingDomain_of_old_slab
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (hslab : ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
        (H.backwardSurvivorIncomingDomain first last hle G))
    {t : ℝ} (ht : t ∈ Ioo (H.time j.castSucc) (H.time j.succ))
    (x : H.backwardSurvivorIncomingDomain first last hle G) :
    (fun v => metricScalarAt (gflow v) x) =ᶠ[𝓝 t]
      (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc hf
          (j.castSucc_lt_succ.le.trans hl) x.val)) := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
  rw [hslab v hv,
    RicciRestriction.metricScalarAt_restrictOpen,
    backwardSurvivorSlabMetric, metricScalarAt_localPull,
    (H.event j).terminal.extendedMetric_before hv.2,
    RicciRestriction.metricScalarAt_restrictOpen]
  rfl

theorem scalar_eventually_eq_backwardSurvivorIncomingDomain_of_incoming_slab
    (L : G.TerminalLimitMetric)
    (hlast : ∀ t ∈ Ioo (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    {t : ℝ} (ht : t ∈ Ioo (H.time last) s)
    (x : H.backwardSurvivorIncomingDomain first last hle G) :
    (fun v => metricScalarAt (gflow v) x) =ᶠ[𝓝 t]
      (fun v => G.flow.scalar v x.val.val) := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
  rw [hlast v hv, backwardSurvivorIncomingMetric,
    metricScalarAt_localPull, L.extendedMetric_before hv.2,
    RicciRestriction.metricScalarAt_restrictOpen]
  rfl

section

variable {E J M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace J] {I : ModelWithCorners ℝ E J}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace J M]
  [IsManifold I ∞ M] [T2Space M]
  (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
  (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorIncomingDomain first last hle G))
  (Phi : M → H.backwardSurvivorIncomingDomain first last hle G)
  (hPhi : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
  {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
  {T Q a b v C : ℝ} (hQ : 0 < Q)
  (hmetric : ∀ u ∈ Icc a b, S.metric u =
    localPullMetric (scaleMetric Q hQ (gflow (T + u / Q))) Phi hPhi)
  (hcarrier : Icc a b ⊆ D.carrier) (hv : v ∈ Ioc a b) (x : M)
  (hbound : |derivWithin (fun u => S.scalar u x) (Iic v) v| ≤ C * S.scalar v x ^ 2)

include hS hmetric hcarrier hv hbound in
theorem abs_derivWithin_scalar_old_slab_le_of_parabolic_backwardSurvivorIncomingDomain
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (hslab : ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
        (H.backwardSurvivorIncomingDomain first last hle G))
    (ht : T + v / Q ∈ Ioo (H.time j.castSucc) (H.time j.succ)) :
    let y := H.backwardSurvivorMap first last hle j.castSucc hf
      (j.castSucc_lt_succ.le.trans hl) (Phi x).val
    |derivWithin (fun t => (H.event j).incoming.flow.scalar t y)
        (Iic (T + v / Q)) (T + v / Q)| ≤
      C * (H.event j).incoming.flow.scalar (T + v / Q) y ^ 2 := by
  have heq := H.scalar_eventually_eq_backwardSurvivorIncomingDomain_of_old_slab
    first last hle G gflow j hf hl hslab ht (Phi x)
  have hb := S.abs_derivWithin_scalar_le_of_parabolic_localPullMetric hS gflow Phi hPhi
    hQ hmetric hcarrier hv x hbound
  rwa [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds] at hb

include hS hmetric hcarrier hv hbound in
theorem abs_derivWithin_scalar_incoming_slab_le_of_parabolic_backwardSurvivorIncomingDomain
    (L : G.TerminalLimitMetric)
    (hlast : ∀ t ∈ Ioo (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (ht : T + v / Q ∈ Ioo (H.time last) s) :
    |derivWithin (fun t => G.flow.scalar t (Phi x).val.val)
        (Iic (T + v / Q)) (T + v / Q)| ≤
      C * G.flow.scalar (T + v / Q) (Phi x).val.val ^ 2 := by
  have heq := H.scalar_eventually_eq_backwardSurvivorIncomingDomain_of_incoming_slab
    first last hle G gflow L hlast ht (Phi x)
  have hb := S.abs_derivWithin_scalar_le_of_parabolic_localPullMetric hS gflow Phi hPhi
    hQ hmetric hcarrier hv x hbound
  rwa [heq.derivWithin_eq_of_nhds, heq.eq_of_nhds] at hb

end

theorem scalar_eventually_eq_backwardSurvivorIncomingDomain_of_closed_slab_endpoint
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (A : (H.stage last).ClosedSlab (H.time last) s)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingDomain first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl)))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl) (A.endpointTerminalLimitMetric (H.stage last)) t)
    (x : H.backwardSurvivorIncomingDomain first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl)) :
    (fun v => metricScalarAt (gflow v) x) =ᶠ[𝓝[Iic s] s]
      (fun v => A.flow.scalar v x.val.val) := by
  filter_upwards [Icc_mem_nhdsLE_of_mem (show s ∈ Ioc (H.time last) s from ⟨A.lt, le_rfl⟩)]
    with t ht
  rw [hlast t ht, backwardSurvivorIncomingMetric, metricScalarAt_localPull,
    A.endpointTerminalLimitMetric_extendedMetric_of_le ht.2,
    RicciRestriction.metricScalarAt_restrictOpen]
  rfl

theorem abs_derivWithin_scalar_closed_slab_endpoint_le_of_parabolic_backwardSurvivorIncomingDomain
    {E J M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace J] {I : ModelWithCorners ℝ E J}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace J M]
    [IsManifold I ∞ M] [T2Space M]
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (A : (H.stage last).ClosedSlab (H.time last) s)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingDomain first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl)))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl) (A.endpointTerminalLimitMetric (H.stage last)) t)
    (Phi : M → H.backwardSurvivorIncomingDomain first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl))
    (hPhi : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T Q a b v C : ℝ} (hQ : 0 < Q)
    (hmetric : ∀ u ∈ Icc a b, S.metric u =
      localPullMetric (scaleMetric Q hQ (gflow (T + u / Q))) Phi hPhi)
    (hcarrier : Icc a b ⊆ D.carrier) (hv : v ∈ Ioc a b) (hclock : T + v / Q = s)
    (x : M)
    (hbound : |derivWithin (fun u => S.scalar u x) (Iic v) v| ≤ C * S.scalar v x ^ 2) :
    |derivWithin (fun t => A.flow.scalar t (Phi x).val.val) (Iic s) s| ≤
      C * A.flow.scalar s (Phi x).val.val ^ 2 := by
  have heq := H.scalar_eventually_eq_backwardSurvivorIncomingDomain_of_closed_slab_endpoint
    first last hle A gflow hlast (Phi x)
  have hb := S.abs_derivWithin_scalar_le_of_parabolic_localPullMetric hS gflow Phi hPhi
    hQ hmetric hcarrier hv x hbound
  rw [hclock] at hb
  rwa [heq.derivWithin_eq_of_mem (mem_Iic.mpr le_rfl),
    heq.eq_of_nhdsWithin (mem_Iic.mpr le_rfl)] at hb

theorem scalar_gradient_bound_closed_slab_endpoint_of_backwardSurvivorIncomingMetric
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (A : (H.stage last).ClosedSlab (H.time last) s)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingDomain first last hle
        (A.restrictIncoming le_rfl A.lt le_rfl)))
    (hg : g = H.backwardSurvivorIncomingMetric first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl) (A.endpointTerminalLimitMetric (H.stage last)) s)
    (x : H.backwardSurvivorIncomingDomain first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl)) {C : ℝ}
    (hbound : ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt g) x v)| ≤
        C * metricScalarAt g x * Real.sqrt (metricScalarAt g x) * Real.sqrt (g.inner x v v)) :
    ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x.val.val,
      |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (A.flow.scalar s) x.val.val w)| ≤
        C * A.flow.scalar s x.val.val * Real.sqrt (A.flow.scalar s x.val.val) *
          Real.sqrt ((A.flow.metric s).inner x.val.val w w) := by
  let G := A.restrictIncoming le_rfl A.lt le_rfl
  let V := H.backwardSurvivorIncomingDomain first last hle G
  let f : V → (H.stage last).Carrier := fun y => y.val.val
  have hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (H.backwardSurvivorDomain first last hle))
      (isLocalDiffeomorph_subtype_val V)
  have hmetric : g = localPullMetric (scaleMetric 1 zero_lt_one (A.flow.metric s)) f hf := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [hg, backwardSurvivorIncomingMetric, localPullMetric_inner,
      A.endpointTerminalLimitMetric_extendedMetric_of_le le_rfl,
      SmoothRiemannianMetric.restrictOpen_inner, H.backwardSurvivorIncomingMap_mfderiv,
      localPullMetric_inner, scaleMetric_inner, one_mul]
    have hd : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f y = ContinuousLinearMap.id ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by
      change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun z : V => z.val.val) y = _
      rw [mfderiv_subtypeVal_comp, mfderiv_subtype_val]
    rw [hd]
    rfl
  have hb := hbound
  rw [hmetric] at hb
  exact scalar_gradient_bound_of_localPull_scaleMetric (A.flow.metric s) f hf zero_lt_one x hb

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end HistoricalIncomingScalarDerivativeSource

section HistoricalNeckLiftSource

noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
  {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.exists_historical_footprint_neck
    {δ₀ eps : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ₀ k)
    (hprecision : δ₀ ≤ eps) (a : ℝ) (ha : 24 < a) (hfit : 4 * a < eps⁻¹)
    (htrace : ∀ x ∈ N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
      Nonempty (BackwardPointTrace H first i.castSucc hle x.val)) :
    let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
    let f := H.backwardSurvivorFootprintMap first i hle K
    let hf := H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K
    ∃ hδ : δ₀ ≤ 2 / a,
      ∃ N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (localPullMetric (H.event i).terminal.metric f hf) (2 / a) k,
        2 / a < 1 / 11 ∧ N'.scale = N.scale ∧ N'.sphereMark = N.sphereMark ∧
        f N'.center = N.center ∧
        f ∘ N'.chart = (N.monoDelta hδ N'.delta_lt_one).chart ∧
        N'.normalizedMetric = N.normalizedMetric.restrictOpenOfSubset
          (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos hδ) := by
  have ha0 : 0 < a := by linarith
  have heps : 0 < eps := N.delta_pos.trans_le hprecision
  have hmul : (4 * a) * eps < 1 := by
    have h := mul_lt_mul_of_pos_right hfit heps
    rwa [inv_mul_cancel₀ heps.ne'] at h
  have hδ : δ₀ ≤ 2 / a := by
    apply (le_div_iff₀ ha0).mpr
    have hh := mul_le_mul_of_nonneg_right hprecision ha0.le
    nlinarith
  have hsmall : 2 / a < 1 / 11 := (div_lt_iff₀ ha0).mpr (by linarith)
  have hδ1 : 2 / a < 1 := hsmall.trans (by norm_num)
  let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
  let N₀ := N.monoDelta hδ hδ1
  have hinv : (2 / a)⁻¹ = a / 2 := by field_simp
  have hsub : range N₀.chart ⊆ K := by
    rintro x ⟨z, rfl⟩
    refine ⟨TopologicalSpace.Opens.inclusion (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le N.delta_pos hδ) z, ?_, rfl⟩
    have hz := z.property
    change -(2 / a)⁻¹ - 1 < z.val.2 ∧ z.val.2 < (2 / a)⁻¹ + 1 at hz
    rw [hinv] at hz
    constructor <;> linarith [hz.1, hz.2]
  have hopen : IsOpen (range N₀.chart) :=
    Manifold.isOpen_range_of_isSmoothEmbedding
      (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, Module.finrank_prod]) N₀.chart_smooth
  have hinside : range N₀.chart ⊆ interior K := interior_maximal hsub hopen
  let f := H.backwardSurvivorFootprintMap first i hle K
  let hf := H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K
  let Φ := H.backwardSurvivorFootprintLift first i hle K htrace N₀.chart hinside
  have hΦ : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ :=
    H.backwardSurvivorFootprintLift_isSmoothEmbedding first i hle K htrace
      N₀.chart hinside N₀.chart_smooth
  have hcomp : f ∘ Φ = N₀.chart :=
    H.backwardSurvivorFootprintMap_comp_lift first i hle K htrace N₀.chart hinside
  let N' := N₀.lift f hf Φ hΦ hcomp
  refine ⟨hδ, N', hsmall, rfl, rfl, ?_, ?_, rfl⟩
  · exact N₀.map_lift_center f hf Φ hΦ hcomp
  · exact N₀.map_lift_chart f hf Φ hΦ hcomp

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.connectedSpace_historical_footprint
    {δ₀ eps : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ₀ k)
    (hprecision : δ₀ ≤ eps) (a : ℝ) (ha : 0 < a) (hfit : 4 * a < eps⁻¹)
    (htrace : ∀ x ∈ N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
      Nonempty (BackwardPointTrace H first i.castSucc hle x.val)) :
    ConnectedSpace (H.backwardSurvivorFootprintInterior first i hle
      (N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})) := by
  let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
  have hinv : eps⁻¹ ≤ δ₀⁻¹ := inv_anti₀ N.delta_pos hprecision
  have hc : IsConnected (interior K) :=
    N.isConnected_interior_image_closedSlab (by positivity : 0 < 3*a) (by linarith)
  have hpre := H.isConnected_preimage_backwardSurvivorTerminalFaceMap first i hle
    (interior K) hc (fun x hx => htrace x (interior_subset hx))
  exact isConnected_iff_connectedSpace.mp hpre

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end HistoricalNeckLiftSource
