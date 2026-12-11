module

public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions.SumProd
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckRebaseStability
public import DifferentialGeometry.Topology.Covering.OpenMapLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.MinimumTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorAction
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

open DifferentialGeometry.Analysis.TimeInterval

@[expose] public section

noncomputable section

open Set Manifold MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman

universe u

variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
  (K : Set G.terminalRegularOpen)

def backwardSurvivorIncomingFootprintStageMap
    (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last) :
    H.backwardSurvivorIncomingFootprint first last hle G K → (H.stage j).Carrier :=
  fun z => H.backwardSurvivorMap first last hle j hf hl z.val.val

theorem backwardSurvivorIncomingFootprintStageMap_isLocalDiffeomorph
    (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last) :
    IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (H.backwardSurvivorIncomingFootprintStageMap first last hle G K j hf hl) :=
  DifferentialGeometry.isLocalDiffeomorph_comp
    (H.backwardSurvivorMap_isLocalDiffeomorph first last hle j hf hl)
    (DifferentialGeometry.isLocalDiffeomorph_comp
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val
        (H.backwardSurvivorIncomingDomain first last hle G))
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val
        (H.backwardSurvivorIncomingFootprint first last hle G K)))

@[simp] theorem backwardSurvivorIncomingFootprintStageMap_last
    (z : H.backwardSurvivorIncomingFootprint first last hle G K) :
    H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl z =
      (H.backwardSurvivorIncomingFootprintMap first last hle G K z).val :=
  H.backwardSurvivorMap_last first last hle z.val.val

theorem backwardSurvivorIncomingFootprintStageMap_crossing
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (z : H.backwardSurvivorIncomingFootprint first last hle G K) :
    (H.event j).RegularCrossing
      (H.backwardSurvivorIncomingFootprintStageMap first last hle G K j.castSucc hf
        (j.castSucc_lt_succ.le.trans hl) z)
      (H.backwardSurvivorIncomingFootprintStageMap first last hle G K j.succ
        (hf.trans j.castSucc_lt_succ.le) hl z) :=
  H.backwardSurvivorMap_crossing first last hle j hf hl z.val.val

private theorem slabMetric_restrict_eq_localPull
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    {t : ℝ} (ht : t < H.time j.succ) :
    ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
      (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K) =
      localPullMetric ((H.event j).incoming.flow.metric t)
        (H.backwardSurvivorIncomingFootprintStageMap first last hle G K j.castSucc hf
          (j.castSucc_lt_succ.le.trans hl))
        (H.backwardSurvivorIncomingFootprintStageMap_isLocalDiffeomorph first last hle G K
          j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) := by
  rw [H.backwardSurvivorSlabMetric_before first last hle j hf hl ht,
    ← DifferentialGeometry.localPullMetric_subtype_val,
    ← DifferentialGeometry.localPullMetric_subtype_val,
    DifferentialGeometry.localPullMetric_comp,
    DifferentialGeometry.localPullMetric_comp]
  · rfl
  · exact DifferentialGeometry.isLocalDiffeomorph_comp
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val
        (H.backwardSurvivorIncomingDomain first last hle G))
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val
        (H.backwardSurvivorIncomingFootprint first last hle G K))

private theorem incomingMetric_restrict_eq_localPull
    {t : ℝ} (ht : t < s) :
    (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
      (H.backwardSurvivorIncomingFootprint first last hle G K) =
      localPullMetric (G.flow.metric t)
        (H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl)
        (H.backwardSurvivorIncomingFootprintStageMap_isLocalDiffeomorph first last hle G K
          last hle le_rfl) := by
  rw [H.backwardSurvivorIncomingMetric_before first last hle G L ht,
    ← DifferentialGeometry.localPullMetric_subtype_val,
    ← DifferentialGeometry.localPullMetric_subtype_val,
    ← DifferentialGeometry.localPullMetric_subtype_val,
    DifferentialGeometry.localPullMetric_comp,
    DifferentialGeometry.localPullMetric_comp]
  · congr 1
    funext z
    exact (H.backwardSurvivorIncomingFootprintStageMap_last first last hle G K z).symm
  · exact DifferentialGeometry.isLocalDiffeomorph_comp
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val
        (H.backwardSurvivorDomain first last hle))
      (DifferentialGeometry.isLocalDiffeomorph_comp
        (DifferentialGeometry.isLocalDiffeomorph_subtype_val
          (H.backwardSurvivorIncomingDomain first last hle G))
        (DifferentialGeometry.isLocalDiffeomorph_subtype_val
          (H.backwardSurvivorIncomingFootprint first last hle G K)))
  · exact DifferentialGeometry.isLocalDiffeomorph_comp
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val
        (H.backwardSurvivorIncomingDomain first last hle G))
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val
        (H.backwardSurvivorIncomingFootprint first last hle G K))

theorem lRegularizedAction_backwardSurvivorIncomingFootprintStageMap
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first last hle G K))
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (hmetric : ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
      S.metric t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
        (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K))
    (T a b : ℝ)
    (α : ℝ → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α)
    (hslab : ∀ v ∈ uIoo a b, T - v ^ 2 ∈ Ico (H.time j.castSucc) (H.time j.succ)) :
    lRegularizedAction S T α a b =
      lRegularizedAction (H.event j).incoming.flow T
        (H.backwardSurvivorIncomingFootprintStageMap first last hle G K j.castSucc hf
          (j.castSucc_lt_succ.le.trans hl) ∘ α) a b := by
  unfold lRegularizedAction
  apply intervalIntegral.integral_congr_uIoo
  intro v hv
  have ht := hslab v hv
  have hm := (hmetric _ ⟨ht.1, ht.2.le⟩).trans
    (slabMetric_restrict_eq_localPull H first last hle G K j hf hl ht.2)
  calc
    _ = lRegularizedLagrangian ((H.event j).incoming.flow.localPullback
        (H.backwardSurvivorIncomingFootprintStageMap first last hle G K j.castSucc hf
          (j.castSucc_lt_succ.le.trans hl))
        (H.backwardSurvivorIncomingFootprintStageMap_isLocalDiffeomorph first last hle G K
          j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) T α v := by
      unfold lRegularizedLagrangian DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar
      rw [hm]
      rfl
    _ = _ := lRegularizedLagrangian_localPullback _ _ _ _ (hα.mdifferentiable one_ne_zero v)

theorem lRegularizedAction_backwardSurvivorIncomingFootprintMap
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first last hle G K))
    (hmetric : ∀ t ∈ Icc (H.time last) s,
      S.metric t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    (T a b : ℝ)
    (α : ℝ → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α)
    (hslab : ∀ v ∈ uIoo a b, T - v ^ 2 ∈ Ico (H.time last) s) :
    lRegularizedAction S T α a b =
      lRegularizedAction G.flow T
        (H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl ∘ α)
        a b := by
  unfold lRegularizedAction
  apply intervalIntegral.integral_congr_uIoo
  intro v hv
  have ht := hslab v hv
  have hm := (hmetric _ ⟨ht.1, ht.2.le⟩).trans
    (incomingMetric_restrict_eq_localPull H first last hle G L K ht.2)
  calc
    _ = lRegularizedLagrangian (G.flow.localPullback
        (H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl)
        (H.backwardSurvivorIncomingFootprintStageMap_isLocalDiffeomorph first last hle G K
          last hle le_rfl)) T α v := by
      unfold lRegularizedLagrangian DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar
      rw [hm]
      rfl
    _ = _ := lRegularizedLagrangian_localPullback _ _ _ _ (hα.mdifferentiable one_ne_zero v)

theorem lRegularizedAction_incomingFootprint_eq_sum
    {D : RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first last hle G K))
    (hS : IsSolutionOn S D)
    (hmetric : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ u ∈ Icc (H.time j.castSucc) (H.time j.succ),
        S.metric u = ((H.backwardSurvivorSlabMetric first last hle j hf hl u).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hcurrent : ∀ u ∈ Icc (H.time last) s,
      S.metric u = (H.backwardSurvivorIncomingMetric first last hle G L u).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    (T : ℝ) (α : ℝ → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α)
    {n : ℕ} (t : ℕ → ℝ) (ht : Monotone t) (ht0 : 0 ≤ t 0)
    (event : Fin n → Fin H.eventCount)
    (hf : ∀ k, first ≤ (event k).castSucc) (hl : ∀ k, (event k).succ ≤ last)
    (hslab : ∀ k : Fin n, ∀ v ∈ uIoo (t k.val) (t (k.val + 1)),
      T - v ^ 2 ∈ Ico (H.time (event k).castSucc) (H.time (event k).succ))
    (hhead : ∀ v ∈ uIoo 0 (t 0), T - v ^ 2 ∈ Ico (H.time last) s)
    (hcarrier : ∀ v ∈ Icc 0 (t n), T - v ^ 2 ∈ D.carrier) :
    lRegularizedAction S T α 0 (t n) =
      lRegularizedAction G.flow T
        (H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl ∘ α)
        0 (t 0) +
      ∑ k : Fin n, lRegularizedAction (H.event (event k)).incoming.flow T
        (H.backwardSurvivorIncomingFootprintStageMap first last hle G K (event k).castSucc
          (hf k) ((event k).castSucc_lt_succ.le.trans (hl k)) ∘ α) (t k.val) (t (k.val + 1)) := by
  have hint (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
      IntervalIntegrable (lRegularizedLagrangian S T α) volume (t a) (t b) := by
    apply intervalIntegrable_lRegularizedLagrangian S hS T (t a) (t b) α hα
    intro v hv
    rw [uIcc_of_le (ht hab)] at hv
    exact hcarrier v ⟨ht0.trans ((ht (Nat.zero_le a)).trans hv.1), hv.2.trans (ht hbn)⟩
  have hint0 : IntervalIntegrable (lRegularizedLagrangian S T α) volume 0 (t 0) := by
    apply intervalIntegrable_lRegularizedLagrangian S hS T 0 (t 0) α hα
    intro v hv
    rw [uIcc_of_le ht0] at hv
    exact hcarrier v ⟨hv.1, hv.2.trans (ht (Nat.zero_le n))⟩
  rw [← lRegularizedAction_add S T α 0 (t 0) (t n) hint0 (hint 0 n (Nat.zero_le n) le_rfl),
    H.lRegularizedAction_backwardSurvivorIncomingFootprintMap first last hle G L K S hcurrent
      T 0 (t 0) α hα hhead]
  congr 1
  rw [← lRegularizedAction_sum S T α (fun k hk => hint k (k + 1) (by omega) hk),
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  exact H.lRegularizedAction_backwardSurvivorIncomingFootprintStageMap first last hle G K S
    (event k) (hf k) (hl k) (hmetric (event k) (hf k) (hl k)) T (t k.val) (t (k.val + 1))
    α hα (hslab k)

theorem exists_backwardSurvivorIncomingFootprint_isSolutionOn_preserving_action
    (hinit : G.flow.metric (H.time last) = H.initialMetric last) :
    ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorIncomingFootprint first last hle G K),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
              (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      (∀ t ∈ Icc (H.time last) s,
        gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      gflow s = localPullMetric L.metric
        (H.backwardSurvivorIncomingFootprintMap first last hle G K)
        (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
      IsSolutionOn ({ metric := gflow } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingFootprint first last hle G K)) (RealTimeInterval.closed (H.time first) s
            ((H.time_strictMono.monotone hle).trans G.lt.le)) ∧
      ∀ (α : ℝ → H.backwardSurvivorIncomingFootprint first last hle G K),
        ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α →
        ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → 0 ≤ t 0 →
        H.time first ≤ s - (t n) ^ 2 →
        ∀ (event : Fin n → Fin H.eventCount)
          (hf : ∀ k, first ≤ (event k).castSucc) (hl : ∀ k, (event k).succ ≤ last),
        (∀ k : Fin n, ∀ v ∈ uIoo (t k.val) (t (k.val + 1)),
          s - v ^ 2 ∈ Ico (H.time (event k).castSucc) (H.time (event k).succ)) →
        (∀ v ∈ uIoo 0 (t 0), s - v ^ 2 ∈ Ico (H.time last) s) →
        LGeometry.Cost.reducedAction gflow s ((t n) ^ 2) (squareRootReparametrization α) =
          lLength G.flow s
            (squareRootReparametrization
              (H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl ∘ α))
            0 ((t 0) ^ 2) +
          ∑ k : Fin n, lLength (H.event (event k)).incoming.flow s
            (squareRootReparametrization
              (H.backwardSurvivorIncomingFootprintStageMap first last hle G K (event k).castSucc
                (hf k) ((event k).castSucc_lt_succ.le.trans (hl k)) ∘ α))
            ((t k.val) ^ 2) ((t (k.val + 1)) ^ 2) := by
  obtain ⟨gflow, hmetric, hcurrent, hterminal, _, hsol⟩ :=
    H.exists_backwardSurvivorIncomingFootprint_isSolutionOn first last hle G L hinit K
  refine ⟨gflow, hmetric, hcurrent, hterminal, hsol, ?_⟩
  intro α hα n t ht ht0 htime event hf hl hslab hhead
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first last hle G K) := { metric := gflow }
  have hn : 0 ≤ t n := ht0.trans (ht (Nat.zero_le n))
  have hcarrier : ∀ v ∈ Icc 0 (t n),
      s - v ^ 2 ∈ (RealTimeInterval.closed (H.time first) s
        ((H.time_strictMono.monotone hle).trans G.lt.le)).carrier := by
    intro v hv
    have hsquare : v ^ 2 ≤ (t n) ^ 2 := (sq_le_sq₀ hv.1 hn).mpr hv.2
    exact ⟨by linarith, sub_le_self _ (sq_nonneg v)⟩
  have hsum := H.lRegularizedAction_incomingFootprint_eq_sum first last hle G L K
    S hsol hmetric hcurrent s α hα t ht ht0 event hf hl hslab hhead hcarrier
  change LGeometry.Cost.reducedAction S.metric s ((t n) ^ 2) (squareRootReparametrization α) = _
  rw [LGeometry.Cost.reducedAction_eq_lLength,
    lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ (sq_nonneg (t n)),
    Real.sqrt_sq hn, hsum]
  congr 1
  · simpa only [zero_pow two_ne_zero] using
      (lLength_squareRootReparametrization_sq G.flow s _ 0 (t 0) le_rfl ht0).symm
  · apply Finset.sum_congr rfl
    intro k _
    exact (lLength_squareRootReparametrization_sq (H.event (event k)).incoming.flow s _
      (t k.val) (t (k.val + 1)) (ht0.trans (ht (Nat.zero_le k.val)))
      (ht0.trans (ht (Nat.zero_le (k.val + 1))))).symm

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.incomingFootprint_stage_maps_extendHorizon
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (first : Fin (H.eventCount + 1)) (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount) (Fin.le_last first)
          j hf (Fin.le_last _) v).restrictOpen
            (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount) (Fin.le_last first) G)).restrictOpen
              (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K))
    (hlast : ∀ v ∈ Icc (H.time (Fin.last H.eventCount)) s,
      gflow v = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount)
        (Fin.le_last first) G L v).restrictOpen
          (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K))
    {t : ℝ} (ht : H.horizon < t) (hts : t < s) :
    let htstart := H.time_le_horizon.trans_lt ht
    let A := H.extendHorizon t ht.le (G.closedPrefix t htstart hts) hinit
    let X := H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K
    let f : (j : A.toHistory.StageInterval first (Fin.last H.eventCount)) → X → (A.stage j.val).Carrier :=
      fun j => H.toHistory.backwardSurvivorIncomingFootprintStageMap first (Fin.last H.eventCount)
        (Fin.le_last first) G K j.val j.property.1 j.property.2
    ∃ hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
      (∀ j, Injective (f j)) ∧
      (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ Fin.last H.eventCount), ∀ z : X,
        (A.toHistory.event i).RegularCrossing
          (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
          (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z)) ∧
      (∀ j, ∀ r ∈ Ioo (A.toHistory.regularizedStageStart t 0 j.val)
        (A.toHistory.regularizedStageEnd t (Real.sqrt (t - H.time first)) j.val),
        gflow (t - r ^ 2) = localPullMetric (A.toHistory.stageMetric j.val (t - r ^ 2)) (f j) (hf j)) := by
  intro htstart A X f
  let hf (j : A.toHistory.StageInterval first (Fin.last H.eventCount)) :
      IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j) :=
    H.toHistory.backwardSurvivorIncomingFootprintStageMap_isLocalDiffeomorph first (Fin.last H.eventCount)
      (Fin.le_last first) G K j.val j.property.1 j.property.2
  refine ⟨hf, ?_, ?_, ?_⟩
  · intro j
    exact (H.toHistory.backwardSurvivorMap_injective first (Fin.last H.eventCount) (Fin.le_last first)
      j.val j.property.1 j.property.2).comp (Subtype.val_injective.comp Subtype.val_injective)
  · intro i hi hl z
    exact H.toHistory.backwardSurvivorIncomingFootprintStageMap_crossing first (Fin.last H.eventCount)
      (Fin.le_last first) G K i hi hl z
  · intro j r hr
    have hstage := A.toHistory.mapsTo_regularizedStage_Ioo t 0 (Real.sqrt (t - H.time first)) j.val hr
    have hphys_le : t - r ^ 2 ≤ t := sub_le_self _ (sq_nonneg r)
    have hphys_s : t - r ^ 2 < s := hphys_le.trans_lt hts
    by_cases hjlast : j.val = Fin.last H.eventCount
    · rcases j with ⟨j, hjfirst, hjlast'⟩
      dsimp only at hjlast
      subst j
      have hlower : H.time (Fin.last H.eventCount) ≤ t - r ^ 2 := A.toHistory.time_le_of_mem_stageDomain hstage
      have hAmetric : A.toHistory.stageMetric (Fin.last H.eventCount) (t - r ^ 2) = G.flow.metric (t - r ^ 2) :=
        A.toHistory.stageMetric_last_of_lt (h := htstart) _
      rw [hAmetric, hlast _ ⟨hlower, hphys_s.le⟩]
      exact EventData.ObservedHistory.incomingMetric_restrict_eq_localPull H.toHistory first (Fin.last H.eventCount)
        (Fin.le_last first) G L K hphys_s
    · have hjN : j.val.val < H.eventCount := by
        have hh : j.val.val < H.eventCount + 1 := j.val.isLt
        have hn : j.val.val ≠ H.eventCount := fun h => hjlast (Fin.ext h)
        omega
      obtain ⟨i, hi⟩ : ∃ i : Fin H.eventCount, j.val = i.castSucc :=
        ⟨⟨j.val.val, hjN⟩, Fin.ext rfl⟩
      rcases j with ⟨j, hjfirst, hjlast'⟩
      dsimp only at hi
      subst j
      change t - r ^ 2 ∈ A.toHistory.stageDomain i.castSucc at hstage
      let iA : Fin A.eventCount := ⟨i.val, i.isLt⟩
      have hstageA : t - r ^ 2 ∈ A.toHistory.stageDomain iA.castSucc := hstage
      have hstage' : t - r ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
        change t - r ^ 2 ∈ Ico (A.time iA.castSucc) (A.time iA.succ)
        simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using hstageA
      have hAmetric : A.toHistory.stageMetric i.castSucc (t - r ^ 2) =
          (H.toHistory.event i).incoming.flow.metric (t - r ^ 2) :=
        EventData.ObservedHistory.stageMetric_castSucc_apply (H := A.toHistory) i _
      change gflow (t - r ^ 2) = localPullMetric (A.toHistory.stageMetric i.castSucc (t - r ^ 2))
        (H.toHistory.backwardSurvivorIncomingFootprintStageMap first (Fin.last H.eventCount)
          (Fin.le_last first) G K i.castSucc hjfirst hjlast') _
      rw [hAmetric, hslabs i hjfirst _ ⟨hstage'.1, hstage'.2.le⟩]
      exact EventData.ObservedHistory.slabMetric_restrict_eq_localPull H.toHistory first (Fin.last H.eventCount)
        (Fin.le_last first) G K i hjfirst (Fin.le_last _) hstage'.2

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.exists_incomingFootprint_regularizedCost_minimum
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (first : Fin (H.eventCount + 1)) (K : Set G.terminalRegularOpen)
 :
    ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc),
        ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow v = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount) (Fin.le_last first)
            j hf (Fin.le_last _) v).restrictOpen
              (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount) (Fin.le_last first) G)).restrictOpen
                (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K)) ∧
      (∀ v ∈ Icc (H.time (Fin.last H.eventCount)) s,
        gflow v = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount)
          (Fin.le_last first) G L v).restrictOpen
            (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K)) ∧
      ∀ (t : ℝ) (ht : H.horizon < t) (hts : t < s),
      let htstart := H.time_le_horizon.trans_lt ht
      let A := H.extendHorizon t ht.le (G.closedPrefix t htstart hts) hinit
      let X := H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K
      let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X) := { metric := gflow }
      let v := Real.sqrt (t - H.time first)
      let f : (j : A.toHistory.StageInterval first (Fin.last H.eventCount)) → X → (A.stage j.val).Carrier :=
        fun j => H.toHistory.backwardSurvivorIncomingFootprintStageMap first (Fin.last H.eventCount)
          (Fin.le_last first) G K j.val j.property.1 j.property.2
      ∀ (Q : Set X), IsCompact Q → ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) (μ B r : ℝ),
      0 ≤ μ → 0 < r →
      (∀ z ∈ Ioo 0 v, ∀ p ∈ Q, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
        μ * g.inner p w w ≤ (gflow (t - z ^ 2)).inner p w w) →
      (∀ j : A.toHistory.StageInterval first (Fin.last H.eventCount),
        ∀ z ∈ Ioo (A.toHistory.regularizedStageStart t 0 j.val) (A.toHistory.regularizedStageEnd t v j.val),
        ∀ p : (A.stage j.val).Carrier, -B ≤ metricScalarAt (A.toHistory.stageMetric j.val (t - z ^ 2)) p) →
      ∀ x : X, x ∈ interior Q →
      (∀ z ∈ frontier Q, ENNReal.ofReal r ≤ riemannianEDistOf g x z) →
      ∀ (y : X) (γ : ℝ → X), ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ → γ 0 = x → γ v = y →
      lRegularizedAction S t γ 0 v < μ * r ^ 2 / (2 * v) - (2 * B / 3) * v ^ 3 →
      ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0 = x ∧ η v = y ∧
        MapsTo η (Icc 0 v) Q ∧ lRegularizedAction S t η 0 v ≤ lRegularizedAction S t γ 0 v ∧
        (lRegularizedAction S t η 0 v : WithTop ℝ) ∈ A.toHistory.regularizedActionValues first
          (Fin.last H.eventCount) (Fin.le_last first) t B 0 v
          (f ⟨Fin.last H.eventCount, Fin.le_last first, le_rfl⟩ x) (f ⟨first, le_rfl, Fin.le_last first⟩ y) ∧
        A.toHistory.regularizedCost first (Fin.last H.eventCount) (Fin.le_last first) t B 0 v
          (f ⟨Fin.last H.eventCount, Fin.le_last first, le_rfl⟩ x) (f ⟨first, le_rfl, Fin.le_last first⟩ y) =
            (lRegularizedAction S t η 0 v : WithTop ℝ) := by
  obtain ⟨gflow, hslabs, hlast, hterminal, hsmooth, hS⟩ :=
    H.toHistory.exists_backwardSurvivorIncomingFootprint_isSolutionOn first (Fin.last H.eventCount)
      (Fin.le_last first) G L hinit K
  refine ⟨gflow, (fun j hf v hv => hslabs j hf (Fin.le_last _) v hv), hlast, ?_⟩
  intro t ht hts htstart A X S v f Q hQ g μ B r hμ hr hcompare hscalar x hx hfront y γ hγ hstart hend hact
  let D := RealTimeInterval.closed (H.time first) s
    ((H.time_strictMono.monotone (Fin.le_last first)).trans G.lt.le)
  obtain ⟨hf, hinj, hcross, hmetric⟩ := H.incomingFootprint_stage_maps_extendHorizon G L hinit first K gflow
    (fun j hj v hv => hslabs j hj (Fin.le_last _) v hv) hlast ht hts
  have hfirst : H.time first < t := (H.toHistory.time_le_horizon_at first).trans_lt ht
  have hv : 0 < v := Real.sqrt_pos.mpr (sub_pos.mpr hfirst)
  have hv2 : v ^ 2 = t - H.time first := Real.sq_sqrt (sub_nonneg.mpr hfirst.le)
  have hupper : t - (0 : ℝ) ^ 2 ∈ A.toHistory.stageDomain (Fin.last H.eventCount) := by
    change t - (0 : ℝ) ^ 2 ∈ A.toHistory.stageDomain (Fin.last A.eventCount)
    simp only [zero_pow two_ne_zero, sub_zero, EventData.ObservedHistory.stageDomain, Fin.lastCases_last]
    exact ⟨htstart.le, le_rfl⟩
  have hlower : t - v ^ 2 ∈ A.toHistory.stageDomain first := by
    rw [hv2, sub_sub_cancel]
    exact A.toHistory.time_mem_stageDomain first
  have hclock : ∀ z ∈ Icc 0 v, t - z ^ 2 ∈ Icc (H.time first) s := by
    intro z hz
    have hz2 := (sq_le_sq₀ hz.1 hv.le).mpr hz.2
    rw [hv2] at hz2
    exact ⟨by simpa only [sub_sub_cancel] using sub_le_sub_left hz2 t,
      (sub_le_self _ (sq_nonneg z)).trans hts.le⟩
  have hreg : ∀ z ∈ Ioo 0 v, t - z ^ 2 ∈ D.regular := by
    intro z hz
    have hz2 := (sq_lt_sq₀ hz.1.le hv.le).mpr hz.2
    rw [hv2] at hz2
    exact ⟨by simpa only [sub_sub_cancel] using sub_lt_sub_left hz2 t,
      (sub_le_self _ (sq_nonneg z)).trans_lt hts⟩
  apply A.toHistory.exists_regularizedCost_minimum_of_joint_metric_of_action_lt_compact_barrier first
    (Fin.last H.eventCount) (Fin.le_last first) f hf hinj Q hQ hcross le_rfl hv hupper hlower
    S hS (Icc (H.time first) s) Subset.rfl hclock hreg hsmooth g hμ hr hmetric hcompare hscalar
    x hx hfront y γ hγ hstart hend
  simpa only [sub_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)] using hact

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

section

set_option autoImplicit false
noncomputable section
open Set Manifold Bundle TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {XH : Type uH} [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
  {M : Type uM}
  (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1))
  (hle : first ≤ last) {s : ℝ}
  (G : (H.stage last).IncomingSlab (H.time last) s)
  (K : Set G.terminalRegularOpen)
  (htrace : ∀ y ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first last hle y.val))

variable (F : M → G.terminalRegularOpen)
  (himage : ∀ z : M, F z ∈ interior K)

theorem backwardSurvivorIncomingFootprintStageMap_lift_eq_point
    (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last) (z : M)
    (A : Surgery.Topology.BackwardPointTrace H first last hle (F z).val) :
    H.backwardSurvivorIncomingFootprintStageMap first last hle G K j hf hl
      (H.backwardSurvivorIncomingFootprintLift first last hle G K htrace F himage z) =
      A.point j hf hl :=
  H.backwardSurvivorMap_eq_point first last hle j hf hl
    (H.backwardSurvivorIncomingFootprintLift first last hle G K htrace F himage z).val.val A

theorem backwardSurvivorIncomingFootprintStageMap_lift_last (z : M) :
    H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl
      (H.backwardSurvivorIncomingFootprintLift first last hle G K htrace F himage z) =
      (F z).val :=
  H.backwardSurvivorIncomingFootprintStageMap_last first last hle G K _

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem RetainedCoreHistory.exists_incomingFootprint_spatial_cost_minimum_of_uniform_escape_barrier
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (first : Fin (H.eventCount + 1)) (K : Set G.terminalRegularOpen)
 :
    ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc),
        ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow v = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount) (Fin.le_last first)
            j hf (Fin.le_last _) v).restrictOpen
              (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount) (Fin.le_last first) G)).restrictOpen
                (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K)) ∧
      (∀ v ∈ Icc (H.time (Fin.last H.eventCount)) s,
        gflow v = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount)
          (Fin.le_last first) G L v).restrictOpen
            (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K)) ∧
      ∀ (t : ℝ) (ht : H.horizon < t) (hts : t < s),
      let htstart := H.time_le_horizon.trans_lt ht
      let A := H.extendHorizon t ht.le (G.closedPrefix t htstart hts) hinit
      let X := H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K
      let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X) := { metric := gflow }
      let v := Real.sqrt (t - H.time first)
      let f : (j : A.toHistory.StageInterval first (Fin.last H.eventCount)) → X → (A.stage j.val).Carrier :=
        fun j => H.toHistory.backwardSurvivorIncomingFootprintStageMap first (Fin.last H.eventCount)
          (Fin.le_last first) G K j.val j.property.1 j.property.2
      ∀ (Q : Set X), IsCompact Q → ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) (μ B r : ℝ),
      0 ≤ μ → 0 ≤ B → 0 < r →
      (∀ z ∈ Ioo 0 v, ∀ p ∈ Q, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
        μ * g.inner p w w ≤ (gflow (t - z ^ 2)).inner p w w) →
      (∀ j : A.toHistory.StageInterval first (Fin.last H.eventCount),
        ∀ z ∈ Ioo (A.toHistory.regularizedStageStart t 0 j.val) (A.toHistory.regularizedStageEnd t v j.val),
        ∀ p : (A.stage j.val).Carrier, -B ≤ metricScalarAt (A.toHistory.stageMetric j.val (t - z ^ 2)) p) →
      ∀ x : X, x ∈ interior Q →
      (∀ z ∈ frontier Q, ENNReal.ofReal r ≤ riemannianEDistOf g x z) →
      6 * v ^ 2 + (4 * B / 3) * v ^ 4 ≤ μ * r ^ 2 →
      ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η 0 = x ∧
        MapsTo η (Icc 0 v) Q ∧ lRegularizedAction S t η 0 v < 3 * v ∧
        (lRegularizedAction S t η 0 v : WithTop ℝ) ∈ A.toHistory.regularizedActionValues first
          (Fin.last H.eventCount) (Fin.le_last first) t B 0 v
          (f ⟨Fin.last H.eventCount, Fin.le_last first, le_rfl⟩ x) (f ⟨first, le_rfl, Fin.le_last first⟩ (η v)) ∧
        A.toHistory.regularizedCost first (Fin.last H.eventCount) (Fin.le_last first) t B 0 v
          (f ⟨Fin.last H.eventCount, Fin.le_last first, le_rfl⟩ x) (f ⟨first, le_rfl, Fin.le_last first⟩ (η v)) =
            (lRegularizedAction S t η 0 v : WithTop ℝ) ∧
        ∀ q : (A.stage first).Carrier, A.toHistory.regularizedCost first
          (Fin.last H.eventCount) (Fin.le_last first) t B 0 v
          (f ⟨Fin.last H.eventCount, Fin.le_last first, le_rfl⟩ x)
          (f ⟨first, le_rfl, Fin.le_last first⟩ (η v)) ≤
            A.toHistory.regularizedCost first (Fin.last H.eventCount) (Fin.le_last first) t B 0 v
              (f ⟨Fin.last H.eventCount, Fin.le_last first, le_rfl⟩ x) q := by
  obtain ⟨gflow, hslabs, hlast, hterminal, hsmooth, hS⟩ :=
    H.toHistory.exists_backwardSurvivorIncomingFootprint_isSolutionOn first (Fin.last H.eventCount)
      (Fin.le_last first) G L hinit K
  refine ⟨gflow, (fun j hf v hv => hslabs j hf (Fin.le_last _) v hv), hlast, ?_⟩
  intro t ht hts htstart A X S v f Q hQ g μ B r hμ hB hr hcompare hscalar x hx hfront hguard
  let D := RealTimeInterval.closed (H.time first) s
    ((H.time_strictMono.monotone (Fin.le_last first)).trans G.lt.le)
  obtain ⟨hf, hinj, hcross, hmetric⟩ := H.incomingFootprint_stage_maps_extendHorizon G L hinit first K gflow
    (fun j hj v hv => hslabs j hj (Fin.le_last _) v hv) hlast ht hts
  have hfirst : H.time first < t := (H.toHistory.time_le_horizon_at first).trans_lt ht
  have hv : 0 < v := Real.sqrt_pos.mpr (sub_pos.mpr hfirst)
  have hv2 : v ^ 2 = t - H.time first := Real.sq_sqrt (sub_nonneg.mpr hfirst.le)
  have hupper : t - (0 : ℝ) ^ 2 ∈ A.toHistory.stageDomain (Fin.last H.eventCount) := by
    change t - (0 : ℝ) ^ 2 ∈ A.toHistory.stageDomain (Fin.last A.eventCount)
    simp only [zero_pow two_ne_zero, sub_zero, EventData.ObservedHistory.stageDomain, Fin.lastCases_last]
    exact ⟨htstart.le, le_rfl⟩
  have hlower : t - v ^ 2 ∈ A.toHistory.stageDomain first := by
    rw [hv2, sub_sub_cancel]
    exact A.toHistory.time_mem_stageDomain first
  have hclock : ∀ z ∈ Icc 0 v, t - z ^ 2 ∈ Icc (H.time first) s := by
    intro z hz
    have hz2 := (sq_le_sq₀ hz.1 hv.le).mpr hz.2
    rw [hv2] at hz2
    exact ⟨by linarith, (sub_le_self _ (sq_nonneg z)).trans hts.le⟩
  have hreg : ∀ z ∈ Ico 0 v, t - z ^ 2 ∈ D.regular := by
    intro z hz
    have hz2 := (sq_lt_sq₀ hz.1 hv.le).mpr hz.2
    rw [hv2] at hz2
    exact ⟨by linarith, (sub_le_self _ (sq_nonneg z)).trans_lt hts⟩
  exact A.toHistory.exists_regularizedCost_spatial_minimum_of_uniform_history_escape_barrier first
    (Fin.last H.eventCount) (Fin.le_last first) f hf hinj Q hQ hcross hv
    (by simpa only [zero_pow two_ne_zero, sub_zero] using hupper) hlower S hS
    (Icc (H.time first) s) Subset.rfl hclock hreg hsmooth g hμ hB hr hmetric hcompare hscalar
    x hx hfront hguard

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u uE uJ uX

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (slabMetric_restrict_eq_localPull incomingMetric_restrict_eq_localPull)

variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
  (K : Set G.terminalRegularOpen)
  (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorIncomingFootprint first last hle G K))
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : Type uJ} [TopologicalSpace J] {I : ModelWithCorners ℝ E J} [I.Boundaryless]
  {X : Type uX} [TopologicalSpace X] [ChartedSpace J X] [IsManifold I ∞ X] [T2Space X]
  (Phi : X → H.backwardSurvivorIncomingFootprint first last hle G K)
  (hPhi : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)

private theorem footprint_scalar_of_incoming_metric
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    {t : ℝ} (ht : t ∈ Ico (H.time last) s)
    (z : H.backwardSurvivorIncomingFootprint first last hle G K) :
    metricScalarAt (gflow t) z = G.flow.scalar t
      (H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl z) := by
  rw [hlast t ⟨ht.1, ht.2.le⟩,
    incomingMetric_restrict_eq_localPull H first last hle G L K ht.2,
    metricScalarAt_localPull]
  rfl

private theorem normalized_scalar_eq_incoming_scalar
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := X))
    {Q t : ℝ} (hQ : 0 < Q)
    (hmetric : S.metric t = localPullMetric
      (scaleMetric Q hQ (gflow (s + t / Q))) Phi hPhi)
    (ht : s + t / Q ∈ Ico (H.time last) s) (x : X) :
    G.flow.scalar (s + t / Q)
      (H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl (Phi x)) =
        Q * S.scalar t x := by
  change _ = Q * metricScalarAt (S.metric t) x
  rw [hmetric, metricScalarAt_localPull, metricScalarAt_scaleMetric,
    footprint_scalar_of_incoming_metric H first last hle G L K gflow hlast ht]
  rw [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]

private theorem rebased_clock {Q q s t v : ℝ} (hQ : Q ≠ 0) (hq : q ≠ 0) :
    s + (t + v / q) / Q = (s + t / Q) + v / (Q * q) := by
  field_simp
  ring

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (slabMetric_restrict_eq_localPull incomingMetric_restrict_eq_localPull)

private theorem normalized_footprint_stage_realization
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.backwardSurvivorSlabMetric first last hle j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hlast : ∀ v ∈ Icc (H.time last) s,
      gflow v = (H.backwardSurvivorIncomingMetric first last hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    {δ : ℝ}
    (Phi : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
    (hinj : Injective Phi)
    {Q : ℝ} (hQ : 0 < Q) (origin : ℝ)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (hmetric : ∀ v, S.metric v = localPullMetric
      (scaleMetric Q hQ (gflow (origin + v / Q))) Phi hPhi) :
    let F := fun (j : H.StageInterval first last) =>
      H.backwardSurvivorIncomingFootprintStageMap first last hle G K j.val j.property.1 j.property.2 ∘ Phi;
    (∀ j, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (F j)) ∧
    (∀ j, Injective (F j)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ),
      (H.event j).RegularCrossing
        (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
        (F ⟨j.succ, hf.trans j.castSucc_lt_succ.le, hl⟩ x)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (v : ℝ),
      origin + v / Q ∈ Ico (H.time j.castSucc) (H.time j.succ) →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (S.metric v).inner x u w = Q * ((H.event j).incoming.flow.metric (origin + v / Q)).inner
          (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x w)) ∧
    (∀ v : ℝ, origin + v / Q ∈ Ico (H.time last) s →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (S.metric v).inner x u w = Q * (G.flow.metric (origin + v / Q)).inner
          (F ⟨last, hle, le_rfl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x w)) := by
  intro F
  have hF (j : H.StageInterval first last) : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (F j) :=
    DifferentialGeometry.isLocalDiffeomorph_comp
      (H.backwardSurvivorIncomingFootprintStageMap_isLocalDiffeomorph first last hle G K
        j.val j.property.1 j.property.2) hPhi
  refine ⟨hF, ?_, ?_, ?_, ?_⟩
  · intro j
    have hs : Injective (H.backwardSurvivorIncomingFootprintStageMap first last hle G K
        j.val j.property.1 j.property.2) :=
      (H.backwardSurvivorMap_injective first last hle j.val j.property.1 j.property.2).comp
        (Subtype.val_injective.comp Subtype.val_injective)
    exact hs.comp hinj
  · intro j hf hl x
    exact H.backwardSurvivorIncomingFootprintStageMap_crossing first last hle G K j hf hl (Phi x)
  · intro j hf hl v hv x u w
    rw [hmetric v, hslabs j hf hl _ ⟨hv.1, hv.2.le⟩,
      slabMetric_restrict_eq_localPull H first last hle G K j hf hl hv.2,
      localPullMetric_inner, scaleMetric_inner, localPullMetric_inner]
    have heq := mfderiv_comp x
      ((H.backwardSurvivorIncomingFootprintStageMap_isLocalDiffeomorph first last hle G K
        j.castSucc hf (j.castSucc_lt_succ.le.trans hl)).mdifferentiable (by simp) (Phi x))
      (hPhi.mdifferentiable (by simp) x)
    rw [heq]
    rfl
  · intro v hv x u w
    rw [hmetric v, hlast _ ⟨hv.1, hv.2.le⟩,
      incomingMetric_restrict_eq_localPull H first last hle G L K hv.2,
      localPullMetric_inner, scaleMetric_inner, localPullMetric_inner]
    have heq := mfderiv_comp x
      ((H.backwardSurvivorIncomingFootprintStageMap_isLocalDiffeomorph first last hle G K
        last hle le_rfl).mdifferentiable (by simp) (Phi x))
      (hPhi.mdifferentiable (by simp) x)
    rw [heq]
    rfl

private theorem rebased_localPullMetric_eq
    {M : Type*}
    [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    {δ ε : ℝ}
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M)
    (Phi : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → M) (hPhi : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
    (f : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (hf : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f)
    {Q q : ℝ} (hQ : 0 < Q) (hq : 0 < q) (s t v : ℝ) :
    localPullMetric (scaleMetric q hq
      (localPullMetric (scaleMetric Q hQ (gflow (s + (t + v / q) / Q))) Phi hPhi)) f hf =
      localPullMetric (scaleMetric (Q * q) (mul_pos hQ hq)
        (gflow ((s + t / Q) + v / (Q * q)))) (Phi ∘ f)
        (DifferentialGeometry.isLocalDiffeomorph_comp hPhi hf) := by
  have htime : s + (t + v / q) / Q = (s + t / Q) + v / (Q * q) :=
    rebased_clock hQ.ne' hq.ne'
  rw [htime]
  apply SmoothRiemannianMetric.ext_inner
  intro x u w
  rw [localPullMetric_inner, scaleMetric_inner, localPullMetric_inner, scaleMetric_inner,
    localPullMetric_inner, scaleMetric_inner,
    mfderiv_comp x (hPhi.mdifferentiable (by simp) (f x)) (hf.mdifferentiable (by simp) x)]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  ring

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem rebased_footprint_metric_and_scalar
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hlast : ∀ v ∈ Icc (H.time last) s,
      gflow v = (H.backwardSurvivorIncomingMetric first last hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    {δ ε : ℝ}
    (Phi : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
    (f : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (hf : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f)
    {Q t : ℝ} (hQ : 0 < Q)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (hmetric : ∀ v, S.metric v = localPullMetric
      (scaleMetric Q hQ (gflow (s + v / Q))) Phi hPhi)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) (hq : 0 < S.scalar t z)
    (ht : s + t / Q ∈ Ico (H.time last) s)
    (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε))
    (hTmetric : ∀ v, T.metric v = localPullMetric
      (scaleMetric (S.scalar t z) hq (S.metric (t + v / S.scalar t z))) f hf) :
    let p := H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl (Phi z);
    let R := G.flow.scalar (s + t / Q) p;
    ∃ hR : 0 < R, ∀ v, T.metric v = localPullMetric
      (scaleMetric R hR (gflow ((s + t / Q) + v / R))) (Phi ∘ f)
      (DifferentialGeometry.isLocalDiffeomorph_comp hPhi hf) := by
  intro p R
  have hscale : R = Q * S.scalar t z :=
    normalized_scalar_eq_incoming_scalar H first last hle G L K gflow Phi hPhi hlast S hQ (hmetric t) ht z
  have hR : 0 < R := hscale.symm ▸ mul_pos hQ hq
  refine ⟨hR, ?_⟩
  intro v
  rw [hTmetric, hmetric]
  have heq := rebased_localPullMetric_eq gflow Phi hPhi f hf hQ hq s t v
  rw [heq]
  apply congrArg (fun g => localPullMetric g (Phi ∘ f)
    (DifferentialGeometry.isLocalDiffeomorph_comp hPhi hf))
  apply SmoothRiemannianMetric.ext_inner
  intro x u w
  simp only [scaleMetric_inner]
  rw [hscale]

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem rebased_incomingFootprint_stage_maps
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.backwardSurvivorSlabMetric first last hle j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hlast : ∀ v ∈ Icc (H.time last) s,
      gflow v = (H.backwardSurvivorIncomingMetric first last hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    {δ ε : ℝ}
    (Phi : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi) (hPhiinj : Injective Phi)
    (f : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (hf : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f) (hfinj : Injective f)
    {Q t : ℝ} (hQ : 0 < Q)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (hmetric : ∀ v, S.metric v = localPullMetric
      (scaleMetric Q hQ (gflow (s + v / Q))) Phi hPhi)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) (y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε) (hcenter : f y = z) (hq : 0 < S.scalar t z)
    (ht : s + t / Q ∈ Ico (H.time last) s)
    (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε))
    (hTmetric : ∀ v, T.metric v = localPullMetric
      (scaleMetric (S.scalar t z) hq (S.metric (t + v / S.scalar t z))) f hf) :
    let p := H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl (Phi z);
    let R := G.flow.scalar (s + t / Q) p;
    let F := fun (j : H.StageInterval first last) =>
      H.backwardSurvivorIncomingFootprintStageMap first last hle G K j.val j.property.1 j.property.2 ∘ (Phi ∘ f);
    R = Q * S.scalar t z ∧ 0 < R ∧ F ⟨last, hle, le_rfl⟩ y = p ∧ T.scalar 0 y = 1 ∧
    (∀ j, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (F j)) ∧
    (∀ j, Injective (F j)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε),
      (H.event j).RegularCrossing
        (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
        (F ⟨j.succ, hf.trans j.castSucc_lt_succ.le, hl⟩ x)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (v : ℝ),
      (s + t / Q) + v / R ∈ Ico (H.time j.castSucc) (H.time j.succ) →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (T.metric v).inner x u w = R * ((H.event j).incoming.flow.metric ((s + t / Q) + v / R)).inner
          (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x w)) ∧
    (∀ v : ℝ, (s + t / Q) + v / R ∈ Ico (H.time last) s →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (T.metric v).inner x u w = R * (G.flow.metric ((s + t / Q) + v / R)).inner
          (F ⟨last, hle, le_rfl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x w)) := by
  intro p R F
  have hscale : R = Q * S.scalar t z :=
    normalized_scalar_eq_incoming_scalar H first last hle G L K gflow Phi hPhi hlast S hQ (hmetric t) ht z
  obtain ⟨hR, hTphysical⟩ := rebased_footprint_metric_and_scalar H first last hle G L K
    gflow hlast Phi hPhi f hf hQ S hmetric z hq ht T hTmetric
  have hbase : T.scalar 0 y = 1 := by
    change metricScalarAt (T.metric 0) y = 1
    rw [hTmetric, metricScalarAt_localPull, metricScalarAt_scaleMetric]
    simp only [zero_div, add_zero]
    rw [hcenter]
    exact inv_mul_cancel₀ hq.ne'
  refine ⟨hscale, hR, ?_, hbase, ?_⟩
  · change H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl (Phi (f y)) = p
    rw [hcenter]
  · exact normalized_footprint_stage_realization H first last hle G L K gflow hslabs hlast
      (Phi ∘ f) (DifferentialGeometry.isLocalDiffeomorph_comp hPhi hf) (hPhiinj.comp hfinj)
      hR (s + t / Q) T hTphysical

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end
end
end

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem NormalizedNeck.normalizedMetric_scalar_center
    {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ : ℝ} {k : ℕ}
    (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck g δ k) :
    metricScalarAt N.normalizedMetric ⟨(N.sphereMark, 0), by
      have h := inv_pos.mpr N.delta_pos
      constructor <;> linarith⟩ = 1 := by
  have hlocal : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N.chart :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv N.chart
      N.chart_smooth.contMDiff
      (fun x => (N.chart_smooth.isImmersion.isImmersionAt x).mfderiv_injective (by simp))
      (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  have heq : N.normalizedMetric = localPullMetric (scaleMetric N.scale N.scale_pos g) N.chart hlocal := by
    apply SmoothRiemannianMetric.ext_inner
    intro x u v
    rw [localPullMetric_inner, scaleMetric_inner]
    exact N.normalized_inner x u v
  rw [heq, metricScalarAt_localPull, DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric, N.marked, ← N.scale_scalar]
  exact inv_mul_cancel₀ N.scale_pos.ne'

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem eventually_exists_rebased_incomingFootprint_strongNeckWitness
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.backwardSurvivorSlabMetric first last hle j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hlast : ∀ v ∈ Icc (H.time last) s,
      gflow v = (H.backwardSurvivorIncomingMetric first last hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) (hε1 : ε < 1)
    (Phi : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi) (hPhiinj : Injective Phi)
    {Q : ℝ} (hQ : 0 < Q)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) (hS : IsSolutionOn S (RealTimeInterval.closed (-2) 0 (by norm_num)))
    (hmetric : ∀ v, S.metric v = localPullMetric
      (scaleMetric Q hQ (gflow (s + v / Q))) Phi hPhi)
    (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) (haxial : x.val.2 = 0) (hscalar : S.scalar 0 x = 1)
    (Z : ℕ → Icc (-(5 / 4 : ℝ)) 0 →
      DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2)
    (hZ : ∀ q v y, Z q v y = iteratedDerivWithin q (fun t =>
      metricTensorField (S.metric t) y - metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
        ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
          (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) y) (Icc (-(5 / 4 : ℝ)) 0) v.1)
    (hbound : ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ ⌈ε⁻¹⌉₊ →
      ∀ v : Icc (-(5 / 4 : ℝ)) 0, ∀ y ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
        let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g y (r + 2)
          (Surgery.Topology.cylinderTensorCovDeriv g (Z q v) r y)) ≤ η) :
    ∀ᶠ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ × ℝ in 𝓝[univ ×ˢ Iio 0] (x, 0),
      s + z.2 / Q ∈ Ioo (H.time last) s ∧
      ∃ (hq : 0 < S.scalar z.2 z.1) (f : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        (hf : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f),
        IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f ∧
        (∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε, (f y).val = (y.val.1, y.val.2 + z.1.val.2)) ∧
        f '' DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest ε ⊆ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ ∧
        MapsTo (parabolicTime z.2 (S.scalar z.2 z.1)) (Icc (-(9 / 8 : ℝ)) 0)
          (Ioc (-(5 / 4 : ℝ)) 0) ∧
        ∃ T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε),
          IsSolutionOn T (RealTimeInterval.closed (-(9 / 8 : ℝ)) 0 (by norm_num)) ∧
          (∀ v, T.metric v = localPullMetric
            (scaleMetric (S.scalar z.2 z.1) hq (S.metric (z.2 + v / S.scalar z.2 z.1))) f hf) ∧
          ∃ W : Perelman.KappaSolutions.StrongNeckWitness S (RealTimeInterval.closed (-2) 0 (by norm_num)) z.1.val.1 z.1 z.2 ε,
            (∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε, W.embedding y = f y) ∧
            (∀ r ∈ Icc (-1 : ℝ) 0, W.jet 0 r = metricTensorField (T.metric r) -
              metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
                ⟨min r 0, (min_le_right r 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε))) ∧
            let center : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε := ⟨(z.1.val.1, 0), by
              have hi := inv_pos.mpr (hδ.trans hδε)
              constructor <;> linarith⟩;
            let p := H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl (Phi z.1);
            let R := G.flow.scalar (s + z.2 / Q) p;
            let F := fun (j : H.StageInterval first last) =>
              H.backwardSurvivorIncomingFootprintStageMap first last hle G K j.val j.property.1 j.property.2 ∘ (Phi ∘ f);
    R = Q * S.scalar z.2 z.1 ∧ 0 < R ∧ F ⟨last, hle, le_rfl⟩ center = p ∧ T.scalar 0 center = 1 ∧
    (∀ j, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (F j)) ∧
    (∀ j, Injective (F j)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε),
      (H.event j).RegularCrossing
        (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
        (F ⟨j.succ, hf.trans j.castSucc_lt_succ.le, hl⟩ x)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (v : ℝ),
      (s + z.2 / Q) + v / R ∈ Ico (H.time j.castSucc) (H.time j.succ) →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (T.metric v).inner x u w = R * ((H.event j).incoming.flow.metric ((s + z.2 / Q) + v / R)).inner
          (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x w)) ∧
    (∀ v : ℝ, (s + z.2 / Q) + v / R ∈ Ico (H.time last) s →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (T.metric v).inner x u w = R * (G.flow.metric ((s + z.2 / Q) + v / R)).inner
          (F ⟨last, hle, le_rfl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x w)) := by
  have : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := inferInstance
  have : IsManifold DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε) := inferInstance
  have : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
    (H.backwardSurvivorIncomingFootprint first last hle G K) := inferInstance
  have hsource := Surgery.Topology.eventually_exists_strongNeckWitness_of_reserved_time_jets hδ hδε hε1 S hS x haxial hscalar Z hZ hbound
  have hfilter : 𝓝[univ ×ˢ Iio (0 : ℝ)] (x, 0) ≤ 𝓝[univ ×ˢ Iic (0 : ℝ)] (x, 0) :=
    nhdsWithin_mono _ (prod_mono Subset.rfl Iio_subset_Iic_self)
  have htime : ∀ᶠ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ × ℝ in 𝓝[univ ×ˢ Iio (0 : ℝ)] (x, 0),
      H.time last < s + z.2 / Q := by
    have hc : ContinuousAt (fun z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ × ℝ => s + z.2 / Q) (x, 0) := by fun_prop
    have hbase : H.time last < s + (0 : ℝ) / Q := by simpa only [zero_div, add_zero] using G.lt
    exact (hc.eventually (Ioi_mem_nhds hbase)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsource.filter_mono hfilter, htime, self_mem_nhdsWithin] with z hz hzt hmem
  obtain ⟨hq, f, hf, hemb, hval, hcapture, hwindow, T, hT, hTmetric, _, W, hembed, hjet⟩ := hz
  have hphys : s + z.2 / Q ∈ Ioo (H.time last) s :=
    ⟨hzt, add_lt_of_neg_right s (div_neg_of_neg_of_pos hmem.2 hQ)⟩
  refine ⟨hphys, hq, f, hf, hemb, hval, hcapture, hwindow, T, hT, hTmetric, W, hembed, hjet, ?_⟩
  intro center p R F
  have hcenter : f center = z.1 := by
    apply Subtype.ext
    have hh := hval center
    change (f center).val = (z.1.val.1, 0 + z.1.val.2) at hh
    simpa only [zero_add, Prod.mk.eta] using hh
  exact rebased_incomingFootprint_stage_maps H first last hle G L K gflow hslabs hlast
    Phi hPhi hPhiinj f hf hemb.isEmbedding.injective hQ S hmetric z.1 center hcenter hq ⟨hphys.1.le, hphys.2⟩ T hTmetric

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
theorem eventually_exists_rebased_incomingFootprint_strongNeckWitness_of_normalizedNeck
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.backwardSurvivorSlabMetric first last hle j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hlast : ∀ v ∈ Icc (H.time last) s,
      gflow v = (H.backwardSurvivorIncomingMetric first last hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) (hε1 : ε < 1)
    (Phi : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
    {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k)
    (hmap : H.backwardSurvivorIncomingFootprintMap first last hle G K ∘ Phi = N.chart)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) (hS : IsSolutionOn S (RealTimeInterval.closed (-2) 0 (by norm_num)))
    (hmetric : ∀ v, S.metric v = localPullMetric
      (scaleMetric N.scale N.scale_pos (gflow (s + v / N.scale))) Phi hPhi)
    (hzero : S.metric 0 = N.normalizedMetric)
    (Z : ℕ → Icc (-(5 / 4 : ℝ)) 0 →
      DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2)
    (hZ : ∀ q v y, Z q v y = iteratedDerivWithin q (fun t =>
      metricTensorField (S.metric t) y - metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
        ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
          (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) y) (Icc (-(5 / 4 : ℝ)) 0) v.1)
    (hbound : ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ ⌈ε⁻¹⌉₊ →
      ∀ v : Icc (-(5 / 4 : ℝ)) 0, ∀ y ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
        let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g y (r + 2)
          (Surgery.Topology.cylinderTensorCovDeriv g (Z q v) r y)) ≤ η) :
    let x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ := ⟨(N.sphereMark, 0), by
      have h := inv_pos.mpr N.delta_pos
      constructor <;> linarith⟩;
    ∀ᶠ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ × ℝ in 𝓝[univ ×ˢ Iio 0] (x, 0),
      s + z.2 / N.scale ∈ Ioo (H.time last) s ∧
      ∃ (hq : 0 < S.scalar z.2 z.1) (f : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        (hf : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f),
        IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f ∧
        (∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε, (f y).val = (y.val.1, y.val.2 + z.1.val.2)) ∧
        f '' DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest ε ⊆ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ ∧
        MapsTo (parabolicTime z.2 (S.scalar z.2 z.1)) (Icc (-(9 / 8 : ℝ)) 0)
          (Ioc (-(5 / 4 : ℝ)) 0) ∧
        ∃ T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε),
          IsSolutionOn T (RealTimeInterval.closed (-(9 / 8 : ℝ)) 0 (by norm_num)) ∧
          (∀ v, T.metric v = localPullMetric
            (scaleMetric (S.scalar z.2 z.1) hq (S.metric (z.2 + v / S.scalar z.2 z.1))) f hf) ∧
          ∃ W : Perelman.KappaSolutions.StrongNeckWitness S (RealTimeInterval.closed (-2) 0 (by norm_num)) z.1.val.1 z.1 z.2 ε,
            (∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε, W.embedding y = f y) ∧
            (∀ r ∈ Icc (-1 : ℝ) 0, W.jet 0 r = metricTensorField (T.metric r) -
              metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
                ⟨min r 0, (min_le_right r 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε))) ∧
            let center : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε := ⟨(z.1.val.1, 0), by
              have hi := inv_pos.mpr (hδ.trans hδε)
              constructor <;> linarith⟩;
            let p := H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl (Phi z.1);
            let R := G.flow.scalar (s + z.2 / N.scale) p;
            let F := fun (j : H.StageInterval first last) =>
              H.backwardSurvivorIncomingFootprintStageMap first last hle G K j.val j.property.1 j.property.2 ∘ (Phi ∘ f);
    R = N.scale * S.scalar z.2 z.1 ∧ 0 < R ∧ F ⟨last, hle, le_rfl⟩ center = p ∧ T.scalar 0 center = 1 ∧
    (∀ j, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (F j)) ∧
    (∀ j, Injective (F j)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε),
      (H.event j).RegularCrossing
        (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
        (F ⟨j.succ, hf.trans j.castSucc_lt_succ.le, hl⟩ x)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (v : ℝ),
      (s + z.2 / N.scale) + v / R ∈ Ico (H.time j.castSucc) (H.time j.succ) →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (T.metric v).inner x u w = R * ((H.event j).incoming.flow.metric ((s + z.2 / N.scale) + v / R)).inner
          (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x w)) ∧
    (∀ v : ℝ, (s + z.2 / N.scale) + v / R ∈ Ico (H.time last) s →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (T.metric v).inner x u w = R * (G.flow.metric ((s + z.2 / N.scale) + v / R)).inner
          (F ⟨last, hle, le_rfl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x w)) := by
  intro x
  have hPhiinj : Injective Phi := by
    intro a b hab
    apply N.chart_smooth.isEmbedding.injective
    have h := congrArg (H.backwardSurvivorIncomingFootprintMap first last hle G K) hab
    change (H.backwardSurvivorIncomingFootprintMap first last hle G K ∘ Phi) a =
      (H.backwardSurvivorIncomingFootprintMap first last hle G K ∘ Phi) b at h
    rwa [hmap] at h
  have hscalar : S.scalar 0 x = 1 := by
    change metricScalarAt (S.metric 0) x = 1
    rw [hzero]
    exact NormalizedNeck.normalizedMetric_scalar_center N
  exact H.eventually_exists_rebased_incomingFootprint_strongNeckWitness first last hle G L K gflow
    hslabs hlast hδ hδε hε1 Phi hPhi hPhiinj N.scale_pos S hS hmetric x rfl hscalar Z hZ hbound

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

section
open Set Filter Topology

private theorem eventually_exists_lift_before_of_nhds_le
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} (hf : 𝓝 (f x) ≤ Filter.map f (𝓝 x))
    {s q : ℝ} (hq : 0 < q)
    {P : X × ℝ → Prop} (hP : ∀ᶠ z in 𝓝[univ ×ˢ Iio 0] (x, 0), P z) :
    ∀ᶠ w in 𝓝[univ ×ˢ Iio s] (f x, s),
      ∃ z : X × ℝ, f z.1 = w.1 ∧ s + z.2 / q = w.2 ∧ z.2 < 0 ∧ P z := by
  have hclock : IsOpenMap (fun t : ℝ => s + t / q) := by
    simpa only [Function.comp_def, div_eq_mul_inv, Homeomorph.coe_mulRight₀] using
      (isOpenMap_add_left s).comp
        (Homeomorph.mulRight₀ q⁻¹ (inv_ne_zero (ne_of_gt hq))).isOpenMap
  have hmap : 𝓝 (Prod.map f (fun t : ℝ => s + t / q) (x, 0)) ≤
      Filter.map (Prod.map f (fun t : ℝ => s + t / q)) (𝓝 (x, 0)) := by
    rw [nhds_prod_eq, nhds_prod_eq, ← Filter.prod_map_map_eq']
    exact Filter.prod_mono hf (hclock.nhds_le 0)
  have hpre : Prod.map f (fun t : ℝ => s + t / q) ⁻¹' (univ ×ˢ Iio s) ⊆
      univ ×ˢ Iio 0 := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    have hz' : s + z.2 / q < s := hz.2
    have hdiv : z.2 / q < 0 := (add_lt_iff_neg_left s).mp hz'
    exact (div_lt_iff₀ hq).mp hdiv |>.trans_eq (zero_mul q)
  have h := DifferentialGeometry.Topology.eventually_exists_preimage_of_nhds_le_map hmap hpre hP
  simp only [Prod.map_apply, zero_div, add_zero] at h
  exact h.mono fun w ⟨z, hz, hzS, hzP⟩ =>
    ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz, hzS.2, hzP⟩

private theorem eventually_exists_lift_before_of_isOpenMap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenMap f) {x : X} {s q : ℝ} (hq : 0 < q)
    {P : X × ℝ → Prop} (hP : ∀ᶠ z in 𝓝[univ ×ˢ Iio 0] (x, 0), P z) :
    ∀ᶠ w in 𝓝[univ ×ˢ Iio s] (f x, s),
      ∃ z : X × ℝ, f z.1 = w.1 ∧ s + z.2 / q = w.2 ∧ z.2 < 0 ∧ P z :=
  eventually_exists_lift_before_of_nhds_le (hf.nhds_le x) hq hP

end

noncomputable section
open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem eventually_exists_rebased_strongNeckWitness_at_incoming_points
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.backwardSurvivorSlabMetric first last hle j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hlast : ∀ v ∈ Icc (H.time last) s,
      gflow v = (H.backwardSurvivorIncomingMetric first last hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) (hε1 : ε < 1)
    (Phi : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi) (hPhiinj : Injective Phi)
    {Q : ℝ} (hQ : 0 < Q)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) (hS : IsSolutionOn S (RealTimeInterval.closed (-2) 0 (by norm_num)))
    (hmetric : ∀ v, S.metric v = localPullMetric
      (scaleMetric Q hQ (gflow (s + v / Q))) Phi hPhi)
    (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) (haxial : x.val.2 = 0) (hscalar : S.scalar 0 x = 1)
    (Z : ℕ → Icc (-(5 / 4 : ℝ)) 0 →
      DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2)
    (hZ : ∀ q v y, Z q v y = iteratedDerivWithin q (fun t =>
      metricTensorField (S.metric t) y - metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
        ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
          (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) y) (Icc (-(5 / 4 : ℝ)) 0) v.1)
    (hbound : ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ ⌈ε⁻¹⌉₊ →
      ∀ v : Icc (-(5 / 4 : ℝ)) 0, ∀ y ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
        let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g y (r + 2)
          (Surgery.Topology.cylinderTensorCovDeriv g (Z q v) r y)) ≤ η) :
    ∀ᶠ pt : (H.stage last).Carrier × ℝ in 𝓝[univ ×ˢ Iio s]
      (H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl (Phi x), s),
      ∃ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ × ℝ,
        H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl (Phi z.1) = pt.1 ∧
        s + z.2 / Q = pt.2 ∧ z.2 < 0 ∧
      pt.2 ∈ Ioo (H.time last) s ∧
      ∃ (hq : 0 < S.scalar z.2 z.1) (f : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        (hf : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f),
        IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f ∧
        (∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε, (f y).val = (y.val.1, y.val.2 + z.1.val.2)) ∧
        f '' DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest ε ⊆ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ ∧
        MapsTo (parabolicTime z.2 (S.scalar z.2 z.1)) (Icc (-(9 / 8 : ℝ)) 0)
          (Ioc (-(5 / 4 : ℝ)) 0) ∧
        ∃ T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε),
          IsSolutionOn T (RealTimeInterval.closed (-(9 / 8 : ℝ)) 0 (by norm_num)) ∧
          (∀ v, T.metric v = localPullMetric
            (scaleMetric (S.scalar z.2 z.1) hq (S.metric (z.2 + v / S.scalar z.2 z.1))) f hf) ∧
          ∃ W : Perelman.KappaSolutions.StrongNeckWitness S (RealTimeInterval.closed (-2) 0 (by norm_num)) z.1.val.1 z.1 z.2 ε,
            (∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε, W.embedding y = f y) ∧
            (∀ r ∈ Icc (-1 : ℝ) 0, W.jet 0 r = metricTensorField (T.metric r) -
              metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
                ⟨min r 0, (min_le_right r 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε))) ∧
            let center : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε := ⟨(z.1.val.1, 0), by
              have hi := inv_pos.mpr (hδ.trans hδε)
              constructor <;> linarith⟩;
            let p := pt.1;
            let R := G.flow.scalar pt.2 p;
            let F := fun (j : H.StageInterval first last) =>
              H.backwardSurvivorIncomingFootprintStageMap first last hle G K j.val j.property.1 j.property.2 ∘ (Phi ∘ f);
    R = Q * S.scalar z.2 z.1 ∧ 0 < R ∧ F ⟨last, hle, le_rfl⟩ center = p ∧ T.scalar 0 center = 1 ∧
    (∀ j, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (F j)) ∧
    (∀ j, Injective (F j)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε),
      (H.event j).RegularCrossing
        (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
        (F ⟨j.succ, hf.trans j.castSucc_lt_succ.le, hl⟩ x)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (v : ℝ),
      pt.2 + v / R ∈ Ico (H.time j.castSucc) (H.time j.succ) →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (T.metric v).inner x u w = R * ((H.event j).incoming.flow.metric (pt.2 + v / R)).inner
          (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x w)) ∧
    (∀ v : ℝ, pt.2 + v / R ∈ Ico (H.time last) s →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (T.metric v).inner x u w = R * (G.flow.metric (pt.2 + v / R)).inner
          (F ⟨last, hle, le_rfl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x w)) := by
  let Ψ := H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl ∘ Phi
  have hΨ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ :=
    isLocalDiffeomorph_comp
      (H.backwardSurvivorIncomingFootprintStageMap_isLocalDiffeomorph first last hle G K
        last hle le_rfl) hPhi
  have hlocal := H.eventually_exists_rebased_incomingFootprint_strongNeckWitness first last hle
    G L K gflow hslabs hlast hδ hδε hε1 Phi hPhi hPhiinj hQ S hS hmetric
    x haxial hscalar Z hZ hbound
  have hpush := eventually_exists_lift_before_of_isOpenMap (s := s) hΨ.isOpenMap hQ hlocal
  filter_upwards [hpush] with w hw
  obtain ⟨z, hpoint, htime, hnegative, hz⟩ := hw
  refine ⟨z, hpoint, htime, hnegative, ?_⟩
  simpa only [← htime, ← hpoint, Ψ, Function.comp_apply] using hz

theorem eventually_exists_rebased_strongNeckWitness_at_incoming_points_of_normalizedNeck
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.backwardSurvivorSlabMetric first last hle j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hlast : ∀ v ∈ Icc (H.time last) s,
      gflow v = (H.backwardSurvivorIncomingMetric first last hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) (hε1 : ε < 1)
    (Phi : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hPhi : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)
    {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k)
    (hmap : H.backwardSurvivorIncomingFootprintMap first last hle G K ∘ Phi = N.chart)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) (hS : IsSolutionOn S (RealTimeInterval.closed (-2) 0 (by norm_num)))
    (hmetric : ∀ v, S.metric v = localPullMetric
      (scaleMetric N.scale N.scale_pos (gflow (s + v / N.scale))) Phi hPhi)
    (hzero : S.metric 0 = N.normalizedMetric)
    (Z : ℕ → Icc (-(5 / 4 : ℝ)) 0 →
      DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2)
    (hZ : ∀ q v y, Z q v y = iteratedDerivWithin q (fun t =>
      metricTensorField (S.metric t) y - metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
        ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
          (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) y) (Icc (-(5 / 4 : ℝ)) 0) v.1)
    (hbound : ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ ⌈ε⁻¹⌉₊ →
      ∀ v : Icc (-(5 / 4 : ℝ)) 0, ∀ y ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
        let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g y (r + 2)
          (Surgery.Topology.cylinderTensorCovDeriv g (Z q v) r y)) ≤ η) :
    ∀ᶠ pt : (H.stage last).Carrier × ℝ in 𝓝[univ ×ˢ Iio s] (N.center.val, s),
      ∃ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ × ℝ,
        H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl (Phi z.1) = pt.1 ∧
        s + z.2 / N.scale = pt.2 ∧ z.2 < 0 ∧
      pt.2 ∈ Ioo (H.time last) s ∧
      ∃ (hq : 0 < S.scalar z.2 z.1) (f : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        (hf : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f),
        IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f ∧
        (∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε, (f y).val = (y.val.1, y.val.2 + z.1.val.2)) ∧
        f '' DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest ε ⊆ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ ∧
        MapsTo (parabolicTime z.2 (S.scalar z.2 z.1)) (Icc (-(9 / 8 : ℝ)) 0)
          (Ioc (-(5 / 4 : ℝ)) 0) ∧
        ∃ T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε),
          IsSolutionOn T (RealTimeInterval.closed (-(9 / 8 : ℝ)) 0 (by norm_num)) ∧
          (∀ v, T.metric v = localPullMetric
            (scaleMetric (S.scalar z.2 z.1) hq (S.metric (z.2 + v / S.scalar z.2 z.1))) f hf) ∧
          ∃ W : Perelman.KappaSolutions.StrongNeckWitness S (RealTimeInterval.closed (-2) 0 (by norm_num)) z.1.val.1 z.1 z.2 ε,
            (∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε, W.embedding y = f y) ∧
            (∀ r ∈ Icc (-1 : ℝ) 0, W.jet 0 r = metricTensorField (T.metric r) -
              metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
                ⟨min r 0, (min_le_right r 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε))) ∧
            let center : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε := ⟨(z.1.val.1, 0), by
              have hi := inv_pos.mpr (hδ.trans hδε)
              constructor <;> linarith⟩;
            let p := pt.1;
            let R := G.flow.scalar pt.2 p;
            let F := fun (j : H.StageInterval first last) =>
              H.backwardSurvivorIncomingFootprintStageMap first last hle G K j.val j.property.1 j.property.2 ∘ (Phi ∘ f);
    R = N.scale * S.scalar z.2 z.1 ∧ 0 < R ∧ F ⟨last, hle, le_rfl⟩ center = p ∧ T.scalar 0 center = 1 ∧
    (∀ j, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (F j)) ∧
    (∀ j, Injective (F j)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ε),
      (H.event j).RegularCrossing
        (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
        (F ⟨j.succ, hf.trans j.castSucc_lt_succ.le, hl⟩ x)) ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last) (v : ℝ),
      pt.2 + v / R ∈ Ico (H.time j.castSucc) (H.time j.succ) →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (T.metric v).inner x u w = R * ((H.event j).incoming.flow.metric (pt.2 + v / R)).inner
          (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨j.castSucc, hf, j.castSucc_lt_succ.le.trans hl⟩) x w)) ∧
    (∀ v : ℝ, pt.2 + v / R ∈ Ico (H.time last) s →
      ∀ x (u w : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x),
        (T.metric v).inner x u w = R * (G.flow.metric (pt.2 + v / R)).inner
          (F ⟨last, hle, le_rfl⟩ x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x u)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F ⟨last, hle, le_rfl⟩) x w)) := by
  let x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ := ⟨(N.sphereMark, 0), by
    have hi := inv_pos.mpr N.delta_pos
    constructor <;> linarith⟩
  let Ψ := H.backwardSurvivorIncomingFootprintStageMap first last hle G K last hle le_rfl ∘ Phi
  have hΨ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ :=
    isLocalDiffeomorph_comp
      (H.backwardSurvivorIncomingFootprintStageMap_isLocalDiffeomorph first last hle G K
        last hle le_rfl) hPhi
  have hcenter : Ψ x = N.center.val := by
    dsimp only [Ψ, Function.comp_apply]
    rw [H.backwardSurvivorIncomingFootprintStageMap_last]
    have h := congrFun hmap x
    exact congrArg Subtype.val (h.trans N.marked)
  have hlocal := H.eventually_exists_rebased_incomingFootprint_strongNeckWitness_of_normalizedNeck
    first last hle G L K gflow hslabs hlast hδ hδε hε1 Phi hPhi N hmap S hS hmetric hzero Z hZ hbound
  have hpush := eventually_exists_lift_before_of_isOpenMap (s := s) hΨ.isOpenMap N.scale_pos hlocal
  rw [hcenter] at hpush
  filter_upwards [hpush] with w hw
  obtain ⟨z, hpoint, htime, hnegative, hz⟩ := hw
  refine ⟨z, hpoint, htime, hnegative, ?_⟩
  simpa only [← htime, ← hpoint, Ψ, Function.comp_apply] using hz

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
