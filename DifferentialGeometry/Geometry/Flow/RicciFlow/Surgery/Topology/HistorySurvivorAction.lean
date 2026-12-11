module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Estimates.Range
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
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFootprint
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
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
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

noncomputable section

open Set Manifold MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman

universe u

theorem intervalIntegrable_lRegularizedLagrangian
    {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M)) (hS : IsSolutionOn S D)
    (T a b : ℝ) (α : ℝ → M) (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α)
    (hcarrier : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.carrier) :
    IntervalIntegrable (lRegularizedLagrangian S T α) volume a b := by
  have hmap : ContinuousOn (fun s : ℝ => (T, s)) (uIcc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hmaps : MapsTo (fun s : ℝ => (T, s)) (uIcc a b)
      {q : ℝ × ℝ | q.1 - q.2 ^ 2 ∈ D.carrier} := hcarrier
  have hc : ContinuousOn (lRegularizedLagrangian S T α) (uIcc a b) :=
    (lRegularizedLagrangian_continuousOn_carrier (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M) (D := D)
      S hS α hα).comp (f := fun s : ℝ => (T, s)) hmap hmaps
  exact ContinuousOn.intervalIntegrable (μ := volume) hc

variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)

theorem backwardSurvivorSlabMetric_before
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    {t : ℝ} (ht : t < H.time i.succ) :
    H.backwardSurvivorSlabMetric first last hle i hf hl t =
      localPullMetric ((H.event i).incoming.flow.metric t)
        (H.backwardSurvivorMap first last hle i.castSucc hf (i.castSucc_lt_succ.le.trans hl))
        (H.backwardSurvivorMap_isLocalDiffeomorph first last hle i.castSucc hf
          (i.castSucc_lt_succ.le.trans hl)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [H.backwardSurvivorSlabMetric_inner,
    (H.event i).terminal.extendedMetric_before ht,
    SmoothRiemannianMetric.restrictOpen_inner, localPullMetric_inner]
  have hd := DifferentialGeometry.mfderiv_subtypeVal_comp (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (H.backwardSurvivorTerminalMap first last hle i hf hl) x
  change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorMap first last hle i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) x =
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorTerminalMap first last hle i hf hl) x at hd
  rw [hd]
  rfl

theorem lRegularizedLagrangian_backwardSurvivorMap
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first last hle))
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    (hmetric : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      S.metric t = H.backwardSurvivorSlabMetric first last hle i hf hl t)
    (T : ℝ) {α : ℝ → H.backwardSurvivorDomain first last hle} {s : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel α s)
    (hs : T - s ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    lRegularizedLagrangian S T α s =
      lRegularizedLagrangian (H.event i).incoming.flow T
        (H.backwardSurvivorMap first last hle i.castSucc hf
          (i.castSucc_lt_succ.le.trans hl) ∘ α) s := by
  let p := H.backwardSurvivorMap first last hle i.castSucc hf (i.castSucc_lt_succ.le.trans hl)
  let hp := H.backwardSurvivorMap_isLocalDiffeomorph first last hle i.castSucc hf
    (i.castSucc_lt_succ.le.trans hl)
  have hm : S.metric (T - s ^ 2) =
      ((H.event i).incoming.flow.localPullback p hp).metric (T - s ^ 2) :=
    (hmetric _ ⟨hs.1, hs.2.le⟩).trans
      (H.backwardSurvivorSlabMetric_before first last hle i hf hl hs.2)
  calc
    _ = lRegularizedLagrangian ((H.event i).incoming.flow.localPullback p hp) T α s := by
      unfold lRegularizedLagrangian DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar
      rw [hm]
    _ = _ := lRegularizedLagrangian_localPullback (H.event i).incoming.flow p hp T hα

theorem lRegularizedAction_backwardSurvivorMap
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first last hle))
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    (hmetric : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      S.metric t = H.backwardSurvivorSlabMetric first last hle i hf hl t)
    (T : ℝ) {α : ℝ → H.backwardSurvivorDomain first last hle}
    (a b : ℝ) (hα : ∀ s ∈ uIoo a b, MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel α s)
    (hslab : ∀ s ∈ uIoo a b, T - s ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    lRegularizedAction S T α a b =
      lRegularizedAction (H.event i).incoming.flow T
        (H.backwardSurvivorMap first last hle i.castSucc hf
          (i.castSucc_lt_succ.le.trans hl) ∘ α) a b := by
  unfold lRegularizedAction
  apply intervalIntegral.integral_congr_uIoo
  intro s hs
  exact H.lRegularizedLagrangian_backwardSurvivorMap first last hle S i hf hl hmetric T
    (hα s hs) (hslab s hs)

theorem sum_lRegularizedAction_backwardSurvivorMap
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first last hle))
    (hS : IsSolutionOn S D) (T : ℝ)
    (α : ℝ → H.backwardSurvivorDomain first last hle)
    (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α)
    {n : ℕ} (t : ℕ → ℝ) (event : Fin n → Fin H.eventCount)
    (hf : ∀ k, first ≤ (event k).castSucc) (hl : ∀ k, (event k).succ ≤ last)
    (hmetric : ∀ k, ∀ u ∈ Icc (H.time (event k).castSucc) (H.time (event k).succ),
      S.metric u = H.backwardSurvivorSlabMetric first last hle (event k) (hf k) (hl k) u)
    (hslab : ∀ k : Fin n, ∀ s ∈ uIoo (t k.val) (t (k.val + 1)),
      T - s ^ 2 ∈ Ico (H.time (event k).castSucc) (H.time (event k).succ))
    (hcarrier : ∀ k < n, ∀ s ∈ uIcc (t k) (t (k + 1)), T - s ^ 2 ∈ D.carrier) :
    (∑ k : Fin n, lRegularizedAction (H.event (event k)).incoming.flow T
      (H.backwardSurvivorMap first last hle (event k).castSucc (hf k)
        ((event k).castSucc_lt_succ.le.trans (hl k)) ∘ α) (t k.val) (t (k.val + 1))) =
      lRegularizedAction S T α (t 0) (t n) := by
  have hint (k : ℕ) (hk : k < n) :
      IntervalIntegrable (lRegularizedLagrangian S T α) volume (t k) (t (k + 1)) := by
    exact intervalIntegrable_lRegularizedLagrangian S hS T (t k) (t (k + 1)) α hα
      (hcarrier k hk)
  calc
    _ = ∑ k : Fin n, lRegularizedAction S T α (t k.val) (t (k.val + 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact (H.lRegularizedAction_backwardSurvivorMap first last hle S
        (event k) (hf k) (hl k) (hmetric k) T (t k.val) (t (k.val + 1))
        (fun s _ => hα.mdifferentiable one_ne_zero s) (hslab k)).symm
    _ = lRegularizedAction S T α (t 0) (t n) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => lRegularizedAction S T α (t k) (t (k + 1))) n]
      exact lRegularizedAction_sum S T α hint

omit hle in
theorem exists_backwardSurvivor_isSolutionOn_preserving_action (hlt : first < last) :
    ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first last hlt.le),
      IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (H.time first) (H.time last) (H.time_strictMono hlt).le) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
          S.metric t = H.backwardSurvivorSlabMetric first last hlt.le i hf hl t) ∧
      (∀ (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last),
        S.metric (H.time j) = H.backwardSurvivorInitialMetric first last hlt.le j hj hl) ∧
      ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
        (T : ℝ) (α : ℝ → H.backwardSurvivorDomain first last hlt.le),
        ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α → ∀ a b : ℝ,
        (∀ s ∈ uIoo a b, T - s ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ)) →
        lRegularizedAction S T α a b =
          lRegularizedAction (H.event i).incoming.flow T
            (H.backwardSurvivorMap first last hlt.le i.castSucc hf
              (i.castSucc_lt_succ.le.trans hl) ∘ α) a b := by
  obtain ⟨G, hslabs, hinitial, _, hS⟩ := H.exists_backwardSurvivor_isSolutionOn first last hlt
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first last hlt.le) :=
    { metric := G }
  refine ⟨S, hS, hslabs, hinitial, ?_⟩
  intro i hf hl T α hα a b hslab
  exact H.lRegularizedAction_backwardSurvivorMap first last hlt.le S i hf hl
    (hslabs i hf hl) T a b (fun s _ => hα.mdifferentiable one_ne_zero s) hslab

theorem reducedAction_backwardSurvivorMap
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first last hle))
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    (hmetric : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      S.metric t = H.backwardSurvivorSlabMetric first last hle i hf hl t)
    (T τ : ℝ) (hτ : 0 ≤ τ) (α : ℝ → H.backwardSurvivorDomain first last hle)
    (hα : ∀ s ∈ Ioo 0 (Real.sqrt τ), MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel α s)
    (hslab : ∀ s ∈ Ioo 0 (Real.sqrt τ),
      T - s ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    LGeometry.Cost.reducedAction S.metric T τ (squareRootReparametrization α) =
      LGeometry.Cost.reducedAction (H.event i).incoming.flow.metric T τ
        (squareRootReparametrization
          (H.backwardSurvivorMap first last hle i.castSucc hf
            (i.castSucc_lt_succ.le.trans hl) ∘ α)) := by
  rw [LGeometry.Cost.reducedAction_eq_lLength, LGeometry.Cost.reducedAction_eq_lLength,
    lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ hτ,
    lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ hτ]
  exact H.lRegularizedAction_backwardSurvivorMap first last hle S i hf hl hmetric T
    0 (Real.sqrt τ) (by simpa only [uIoo_of_le (Real.sqrt_nonneg τ)] using hα)
    (by simpa only [uIoo_of_le (Real.sqrt_nonneg τ)] using hslab)

theorem reducedAction_eq_sum_stage_lLength
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first last hle))
    (hS : IsSolutionOn S D) (T τ : ℝ) (hτ : 0 ≤ τ)
    (α : ℝ → H.backwardSurvivorDomain first last hle)
    (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α)
    {n : ℕ} (t : ℕ → ℝ) (ht : ∀ k ≤ n, 0 ≤ t k)
    (hzero : t 0 = 0) (hlast : t n = Real.sqrt τ) (event : Fin n → Fin H.eventCount)
    (hf : ∀ k, first ≤ (event k).castSucc) (hl : ∀ k, (event k).succ ≤ last)
    (hmetric : ∀ k, ∀ u ∈ Icc (H.time (event k).castSucc) (H.time (event k).succ),
      S.metric u = H.backwardSurvivorSlabMetric first last hle (event k) (hf k) (hl k) u)
    (hslab : ∀ k : Fin n, ∀ s ∈ uIoo (t k.val) (t (k.val + 1)),
      T - s ^ 2 ∈ Ico (H.time (event k).castSucc) (H.time (event k).succ))
    (hcarrier : ∀ k < n, ∀ s ∈ uIcc (t k) (t (k + 1)), T - s ^ 2 ∈ D.carrier) :
    LGeometry.Cost.reducedAction S.metric T τ (squareRootReparametrization α) =
      ∑ k : Fin n, lLength (H.event (event k)).incoming.flow T
        (squareRootReparametrization
          (H.backwardSurvivorMap first last hle (event k).castSucc (hf k)
            ((event k).castSucc_lt_succ.le.trans (hl k)) ∘ α))
        ((t k.val) ^ 2) ((t (k.val + 1)) ^ 2) := by
  rw [LGeometry.Cost.reducedAction_eq_lLength,
    lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ hτ,
    ← hzero, ← hlast]
  rw [← H.sum_lRegularizedAction_backwardSurvivorMap first last hle S hS T α hα
    t event hf hl hmetric hslab hcarrier]
  apply Finset.sum_congr rfl
  intro k _
  exact (lLength_squareRootReparametrization_sq (H.event (event k)).incoming.flow T _
    (t k.val) (t (k.val + 1)) (ht k.val k.isLt.le) (ht (k.val + 1) k.isLt)).symm

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u})

theorem exists_backwardSurvivor_isSolutionOn_action_mem_history
    (first last : Fin (H.eventCount + 1)) (hlt : first < last) :
    ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first last hlt.le),
      IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (H.time first) (H.time last) (H.time_strictMono hlt).le) ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
          S.metric t = H.backwardSurvivorSlabMetric first last hlt.le i hf hl t) ∧
      (∀ (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last),
        S.metric (H.time j) = H.backwardSurvivorInitialMetric first last hlt.le j hj hl) ∧
      ∀ γ : ℝ → H.backwardSurvivorDomain first last hlt.le,
        ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ →
        lRegularizedAction S (H.time last) γ 0 (Real.sqrt (H.time last - H.time first)) ∈
          H.regularizedC1ActionValues first last hlt.le (H.time last) 0
            (Real.sqrt (H.time last - H.time first)) (γ 0).val
            (H.backwardSurvivorMap first last hlt.le first le_rfl hlt.le
              (γ (Real.sqrt (H.time last - H.time first)))) := by
  obtain ⟨S, hS, hslabs, hinitial, _⟩ := H.exists_backwardSurvivor_isSolutionOn_preserving_action first last hlt
  refine ⟨S, hS, hslabs, hinitial, ?_⟩
  intro γ hγ
  let T := H.time last
  let v := Real.sqrt (H.time last - H.time first)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = H.time last - H.time first := Real.sq_sqrt (sub_nonneg.mpr (H.time_strictMono hlt).le)
  have hupper : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    simp only [zero_pow two_ne_zero, sub_zero, T]
    exact ⟨le_rfl, H.time_le_stageEndTime last⟩
  have hlower : T - v ^ 2 ∈ H.stageDomain first := by
    rw [hv2]
    simpa only [T, sub_sub_cancel] using H.time_mem_stageDomain first
  let f : (j : H.StageInterval first last) → H.backwardSurvivorDomain first last hlt.le → (H.stage j.val).Carrier :=
    fun j => H.backwardSurvivorMap first last hlt.le j.val j.property.1 j.property.2
  have hf (j : H.StageInterval first last) : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j) :=
    H.backwardSurvivorMap_isLocalDiffeomorph first last hlt.le j.val j.property.1 j.property.2
  have hmetric (j : H.StageInterval first last)
      (t : ℝ) (ht : t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) :
      S.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j) := by
    by_cases hjlast : j.val = last
    · have he : H.regularizedStageEnd T v j.val = 0 := by
        rw [hjlast, regularizedStageEnd]
        simp only [T, max_eq_right (sub_le_self _ (sq_nonneg v)), sub_self, Real.sqrt_zero]
      have hs : 0 ≤ H.regularizedStageStart T 0 j.val := Real.sqrt_nonneg _
      rw [he] at ht
      exact False.elim ((not_lt_of_ge hs) (ht.1.trans ht.2))
    · have hjlt : j.val < last := lt_of_le_of_ne j.property.2 hjlast
      rcases j with ⟨j, hjfirst, hjlast'⟩
      cases j using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last last) hjlt).elim
      | cast i =>
        have hiLast : i.succ ≤ last := hjlt
        have hstage := H.mapsTo_regularizedStage_Ioo T 0 v i.castSucc ht
        simp only [stageDomain, Fin.lastCases_castSucc, mem_Ico] at hstage
        have hh := (hslabs i hjfirst hiLast _ ⟨hstage.1, hstage.2.le⟩).trans
          (H.backwardSurvivorSlabMetric_before first last hlt.le i hjfirst hiLast hstage.2)
        simpa only [stageMetric, Fin.lastCases_castSucc, f] using hh
  have hmem := H.action_mem_regularizedC1ActionValues_of_common_curve first last hlt.le f hf
    (fun i hi hl z => H.backwardSurvivorMap_crossing first last hlt.le i hi hl z) S hS T le_rfl hv
    hupper hlower (fun t ht => by
      change H.time first ≤ T - t ^ 2 ∧ T - t ^ 2 ≤ H.time last
      have ht2 := (sq_le_sq₀ ht.1 hv).mpr ht.2
      refine ⟨?_, sub_le_self _ (sq_nonneg t)⟩
      calc
        H.time first = T - v ^ 2 := by rw [hv2]; simp only [T, sub_sub_cancel]
        _ ≤ T - t ^ 2 := sub_le_sub_left ht2 T) hmetric γ hγ
  simpa only [f, backwardSurvivorMap_last] using hmem

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

noncomputable section

open Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

universe u

variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)
  (K : Set (H.event i).incoming.terminalRegularOpen)

private theorem survivor_metric_bound
    {c : ℝ} (hcs : c ≤ H.time i.succ)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs)) (C b : ℝ) (hb : 0 ≤ b) (hback : c ≤ H.time i.succ - b ^ 2)
    (hRm : ∀ t ∈ Icc c (H.time i.succ),
      ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (s : ℝ) (hs : s ∈ Icc 0 b)
    (x : H.backwardSurvivorFootprintInterior first i hle K) (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    (S.metric (H.time i.succ)).inner x v v ≤
      Real.exp (18 * Real.sqrt C * b ^ 2) *
        (S.metric (H.time i.succ - s ^ 2)).inner x v v := by
  have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb).mpr hs.2
  have ht : H.time i.succ - s ^ 2 ∈ Icc c (H.time i.succ) := by
    constructor <;> linarith [sq_nonneg s]
  have hm := (metric_inner_exp_bounds_of_curvature_bound S hS
    (a := c) (b := H.time i.succ) Subset.rfl Subset.rfl x (fun t ht => hRm t ht x)
    (show H.time i.succ ∈ Icc c (H.time i.succ) from ⟨hcs, le_rfl⟩) ht v).2
  have heq : |H.time i.succ - (H.time i.succ - s ^ 2)| = s ^ 2 := by
    rw [sub_sub_cancel, abs_of_nonneg (sq_nonneg s)]
  rw [heq] at hm
  have hm' : (S.metric (H.time i.succ)).inner x v v ≤
      Real.exp (18 * Real.sqrt C * s ^ 2) *
        (S.metric (H.time i.succ - s ^ 2)).inner x v v := by
    simpa [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, show (2 : ℝ) * 3 ^ 2 = 18 by norm_num] using hm
  exact hm'.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs2
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg C))))
    (DifferentialGeometry.metric_inner_self_nonneg _ _ _))

private theorem survivor_potential_bound
    {c : ℝ}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K))
    (C b : ℝ) (hb : 0 ≤ b) (hback : c ≤ H.time i.succ - b ^ 2)
    (hRm : ∀ t ∈ Icc c (H.time i.succ),
      ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (s : ℝ) (hs : s ∈ Icc 0 b)
    (x : H.backwardSurvivorFootprintInterior first i hle K) :
    -18 * b ^ 2 * Real.sqrt C ≤ 2 * s ^ 2 * S.scalar (H.time i.succ - s ^ 2) x := by
  have hp := lRegularizedPot_lower_rm S C (H.time i.succ) b hb
    (fun t ht x => hRm t ⟨hback.trans ht.1, ht.2⟩ x) s hs x
  change -2 * b ^ 2 * ((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt C) ≤ _ at hp
  have hn : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 = 9 := by norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  rw [hn] at hp
  convert hp using 1
  ring

theorem riemannianEDistOf_le_backwardSurvivorFootprint_of_action_le
    {c : ℝ} (hcs : c ≤ H.time i.succ)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs))
    (hterminal : S.metric (H.time i.succ) = localPullMetric (H.event i).terminal.metric
      (H.backwardSurvivorFootprintMap first i hle K)
      (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K))
    (C b A : ℝ) (hb : 0 ≤ b) (hback : c ≤ H.time i.succ - b ^ 2)
    (hRm : ∀ t ∈ Icc c (H.time i.succ),
      ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (α : ℝ → H.backwardSurvivorFootprintInterior first i hle K)
    (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α)
    (hact : lRegularizedAction S (H.time i.succ) α 0 b ≤ A) :
    ∀ s ∈ Icc 0 b, riemannianEDistOf (H.event i).terminal.metric
      (H.backwardSurvivorFootprintMap first i hle K (α 0))
      (H.backwardSurvivorFootprintMap first i hle K (α s)) ≤
      ENNReal.ofReal (Real.sqrt b * Real.sqrt
        (2 * Real.exp (18 * Real.sqrt C * b ^ 2) * (A + 18 * b ^ 3 * Real.sqrt C))) := by
  have htime : ∀ s ∈ Icc 0 b,
      H.time i.succ - s ^ 2 ∈ (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs).carrier := by
    intro s hs
    have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb).mpr hs.2
    constructor <;> linarith [sq_nonneg s]
  have hd := riemannianEDistOf_le_of_lRegularizedAction_le S hS (S.metric (H.time i.succ))
    (H.time i.succ) 0 b A (-18 * b ^ 2 * Real.sqrt C) (Real.exp (18 * Real.sqrt C * b ^ 2))
    hb (Real.exp_pos _).le α hα htime
    (fun s hs v => survivor_metric_bound H first i hle K hcs S hS C b hb hback hRm s hs (α s) v)
    (fun s hs => survivor_potential_bound H first i hle K S C b hb hback hRm s hs (α s)) hact
  intro s hs
  have hpull := DifferentialGeometry.Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    (S.metric (H.time i.succ)) (H.event i).terminal.metric
    (H.backwardSurvivorFootprintMap first i hle K)
    (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K)
    (c := 1) zero_lt_one (fun x v => by rw [hterminal, localPullMetric_inner, one_mul]) (α 0) (α s)
  simp only [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] at hpull
  refine hpull.trans ((hd s hs).trans_eq ?_)
  rw [sub_zero]
  congr 2
  congr 1
  ring

theorem backwardSurvivorFootprint_action_ge_of_reaches_radius
    {c : ℝ} (hcs : c ≤ H.time i.succ)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs))
    (hterminal : S.metric (H.time i.succ) = localPullMetric (H.event i).terminal.metric
      (H.backwardSurvivorFootprintMap first i hle K)
      (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K))
    (C b r : ℝ) (hb : 0 < b) (hr : 0 ≤ r) (hback : c ≤ H.time i.succ - b ^ 2)
    (hRm : ∀ t ∈ Icc c (H.time i.succ),
      ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (α : ℝ → H.backwardSurvivorFootprintInterior first i hle K)
    (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α)
    (hexit : ∃ s ∈ Icc 0 b, ENNReal.ofReal r ≤
      riemannianEDistOf (H.event i).terminal.metric
        (H.backwardSurvivorFootprintMap first i hle K (α 0))
        (H.backwardSurvivorFootprintMap first i hle K (α s))) :
    r ^ 2 / (2 * b * Real.exp (18 * Real.sqrt C * b ^ 2)) -
        18 * b ^ 3 * Real.sqrt C ≤ lRegularizedAction S (H.time i.succ) α 0 b := by
  let A := lRegularizedAction S (H.time i.succ) α 0 b
  let Q := Real.exp (18 * Real.sqrt C * b ^ 2)
  let L := 18 * b ^ 3 * Real.sqrt C
  have hbound := H.riemannianEDistOf_le_backwardSurvivorFootprint_of_action_le first i hle K
    hcs S hS hterminal C b A hb.le hback hRm α hα le_rfl
  obtain ⟨s, hs, hradius⟩ := hexit
  have hrroot : r ≤ Real.sqrt b * Real.sqrt (2 * Q * (A + L)) := by
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg _))).mp
      (hradius.trans (hbound s hs))
  have hQ : 0 < Q := Real.exp_pos _
  have hbudget : 0 ≤ 2 * Q * (A + L) := by
    have hpot := survivor_potential_bound H first i hle K S C b hb.le hback hRm
    have hnonneg : 0 ≤ A + L := by
      have ht : ∀ s ∈ Icc 0 b,
          H.time i.succ - s ^ 2 ∈ (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs).carrier := by
        intro s hs
        have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb.le).mpr hs.2
        constructor <;> linarith [sq_nonneg s]
      have hLag : IntervalIntegrable (lRegularizedLagrangian S (H.time i.succ) α) volume 0 b := by
        have hmap : ContinuousOn (fun s : ℝ => (H.time i.succ, s)) (Icc 0 b) :=
          (continuous_const.prodMk continuous_id).continuousOn
        have hmaps : MapsTo (fun s : ℝ => (H.time i.succ, s)) (Icc 0 b)
            {q : ℝ × ℝ | q.1 - q.2 ^ 2 ∈
              (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs).carrier} := ht
        exact ((lRegularizedLagrangian_continuousOn_carrier (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) S hS α hα).comp
          (f := fun s : ℝ => (H.time i.succ, s)) hmap hmaps).intervalIntegrable_of_Icc hb.le
      have hlow : (-18 * b ^ 2 * Real.sqrt C) * b ≤ A := by
        have hi := intervalIntegral.integral_mono_on hb.le intervalIntegrable_const hLag
          (fun s hs => (hpot s hs (α s)).trans (by
            change 2 * s ^ 2 * S.scalar _ (α s) ≤ (1 / 2 : ℝ) * _ + _
            have hn := DifferentialGeometry.metric_inner_self_nonneg
              (S.metric (H.time i.succ - s ^ 2)) (α s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α s)
            linarith))
        simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, A,
          lRegularizedAction, mul_comm] using hi
      dsimp only [L]
      nlinarith
    exact mul_nonneg (mul_pos (by norm_num) hQ).le hnonneg
  have hsquare := (sq_le_sq₀ hr
    (mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg _))).mpr hrroot
  rw [mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hbudget] at hsquare
  have hdiv : r ^ 2 / (2 * b * Q) ≤ A + L := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * b * Q)).mpr
    nlinarith
  exact sub_le_iff_le_add.mpr hdiv

theorem backwardSurvivorFootprint_reducedAction_ge_of_reaches_radius
    {c : ℝ} (hcs : c ≤ H.time i.succ)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs))
    (hterminal : S.metric (H.time i.succ) = localPullMetric (H.event i).terminal.metric
      (H.backwardSurvivorFootprintMap first i hle K)
      (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K))
    (C b r : ℝ) (hb : 0 < b) (hr : 0 ≤ r) (hback : c ≤ H.time i.succ - b ^ 2)
    (hRm : ∀ t ∈ Icc c (H.time i.succ),
      ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (α : ℝ → H.backwardSurvivorFootprintInterior first i hle K)
    (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α)
    (hexit : ∃ s ∈ Icc 0 b, ENNReal.ofReal r ≤
      riemannianEDistOf (H.event i).terminal.metric
        (H.backwardSurvivorFootprintMap first i hle K (α 0))
        (H.backwardSurvivorFootprintMap first i hle K (α s))) :
    r ^ 2 / (2 * b * Real.exp (18 * Real.sqrt C * b ^ 2)) - 18 * b ^ 3 * Real.sqrt C ≤
      LGeometry.Cost.reducedAction S.metric (H.time i.succ) (b ^ 2) (squareRootReparametrization α) := by
  rw [LGeometry.Cost.reducedAction_eq_lLength,
    lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ (sq_nonneg b),
    Real.sqrt_sq hb.le]
  exact H.backwardSurvivorFootprint_action_ge_of_reaches_radius first i hle K
    hcs S hS hterminal C b r hb hr hback hRm α hα hexit

theorem backwardSurvivorFootprint_mapsTo_ball_of_reducedAction_lt
    {c : ℝ} (hcs : c ≤ H.time i.succ)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed c (H.time i.succ) hcs))
    (hterminal : S.metric (H.time i.succ) = localPullMetric (H.event i).terminal.metric
      (H.backwardSurvivorFootprintMap first i hle K)
      (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K))
    (C b r : ℝ) (hb : 0 < b) (hr : 0 ≤ r) (hback : c ≤ H.time i.succ - b ^ 2)
    (hRm : ∀ t ∈ Icc c (H.time i.succ),
      ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (α : ℝ → H.backwardSurvivorFootprintInterior first i hle K)
    (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α)
    (hact : LGeometry.Cost.reducedAction S.metric (H.time i.succ) (b ^ 2) (squareRootReparametrization α) <
      r ^ 2 / (2 * b * Real.exp (18 * Real.sqrt C * b ^ 2)) - 18 * b ^ 3 * Real.sqrt C) :
    MapsTo (H.backwardSurvivorFootprintMap first i hle K ∘ α) (Icc 0 b)
      {x | riemannianEDistOf (H.event i).terminal.metric
        (H.backwardSurvivorFootprintMap first i hle K (α 0)) x < ENNReal.ofReal r} := by
  intro s hs
  by_contra hnot
  have hreach : ENNReal.ofReal r ≤ riemannianEDistOf (H.event i).terminal.metric
      (H.backwardSurvivorFootprintMap first i hle K (α 0))
      (H.backwardSurvivorFootprintMap first i hle K (α s)) := le_of_not_gt hnot
  exact (not_lt_of_ge (H.backwardSurvivorFootprint_reducedAction_ge_of_reaches_radius
    first i hle K hcs S hS hterminal C b r hb hr hback hRm α hα ⟨s, hs, hreach⟩)) hact

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
