module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorWindowStage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryStaticIdentification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VolumeBridgeLateHist
public import DifferentialGeometry.Geometry.Metric.QuadraticComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageLift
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

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold Bundle DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section Bridge

theorem inner_comp_carrierHomeo {A B : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : A = B)
    {gA : A.Metric} {gB : B.Metric} (hg : HEq gA gB) {X : Type*} [TopologicalSpace X]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X] (f : X → A.Carrier) (x : X)
    (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    gB.inner (carrierHomeo h (f x))
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => carrierHomeo h (f y)) x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => carrierHomeo h (f y)) x w) =
      gA.inner (f x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x w) := by
  subst h
  rw [eq_of_heq hg]
  rfl

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

def windowQuad (T : ObservationTower P g) (N : ℕ)
    (Fs Ls : Fin ((T.history N).eventCount + 1)) (hFL : Fs ≤ Ls) (J : Set ℝ)
    (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (T.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (T.history N).horizon), t ∈ J →
      Fs ≤ (T.history N).activeStage ⟨t, h0, h1⟩ ∧ (T.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)
    (t : ℝ) (ht : t ∈ J) (x : (T.history N).backwardSurvivorDomain Fs Ls hFL)
    (u : TangentSpace (𝓡 3) x) : ℝ :=
  (postMetric T t).inner (windowEmbed T N Fs Ls hFL J hJh hst t ht x)
    (mfderiv (𝓡 3) (𝓡 3) (windowEmbed T N Fs Ls hFL J hJh hst t ht) x u)
    (mfderiv (𝓡 3) (𝓡 3) (windowEmbed T N Fs Ls hFL J hJh hst t ht) x u)

theorem windowQuad_eq (T : ObservationTower P g) (N : ℕ)
    (Fs Ls : Fin ((T.history N).eventCount + 1)) (hFL : Fs ≤ Ls) (J : Set ℝ)
    (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (T.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (T.history N).horizon), t ∈ J →
      Fs ≤ (T.history N).activeStage ⟨t, h0, h1⟩ ∧ (T.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)
    (t : ℝ) (ht : t ∈ J) (x : (T.history N).backwardSurvivorDomain Fs Ls hFL)
    (u : TangentSpace (𝓡 3) x) :
    windowQuad T N Fs Ls hFL J hJh hst t ht x u =
      ((T.history N).stageMetric
          ((T.history N).activeStage ⟨t, (hJh t ht).1, (hJh t ht).2⟩) t).inner
        ((T.history N).backwardSurvivorMap Fs Ls hFL
          ((T.history N).activeStage ⟨t, (hJh t ht).1, (hJh t ht).2⟩)
          (hst t (hJh t ht).1 (hJh t ht).2 ht).1 (hst t (hJh t ht).1 (hJh t ht).2 ht).2 x)
        (mfderiv (𝓡 3) (𝓡 3) ((T.history N).backwardSurvivorMap Fs Ls hFL
          ((T.history N).activeStage ⟨t, (hJh t ht).1, (hJh t ht).2⟩)
          (hst t (hJh t ht).1 (hJh t ht).2 ht).1 (hst t (hJh t ht).1 (hJh t ht).2 ht).2) x u)
        (mfderiv (𝓡 3) (𝓡 3) ((T.history N).backwardSurvivorMap Fs Ls hFL
          ((T.history N).activeStage ⟨t, (hJh t ht).1, (hJh t ht).2⟩)
          (hst t (hJh t ht).1 (hJh t ht).2 ht).1 (hst t (hJh t ht).1 (hJh t ht).2 ht).2) x u) :=
  inner_comp_carrierHomeo
    (postStage_eq_stage_active T N ⟨t, (hJh t ht).1, (hJh t ht).2⟩).symm
    (DifferentialGeometry.RicciFlow.LongTime.postMetric_heq_stageMetric T N ⟨t, (hJh t ht).1, (hJh t ht).2⟩).symm _ x u u

end Bridge

section Slab

theorem stageMetric_quad_continuousOn (H : EventData.ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) :
    ∃ A : Set ℝ, H.stageDomain j ⊆ A ∧
      ContinuousOn (fun p : ℝ × TangentBundle DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage j).Carrier =>
        (H.stageMetric j p.1).inner p.2.proj p.2.2 p.2.2) (A ×ˢ univ) := by
  cases j using Fin.lastCases with
  | last =>
    by_cases hlt : H.time (Fin.last H.eventCount) < H.horizon
    · refine ⟨Icc (H.time (Fin.last H.eventCount)) H.horizon, ?_, ?_⟩
      · simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last]
        exact subset_rfl
      · have h := (H.finalSlab hlt).equation.smoothMetric.metricQuadratic_continuousOn_carrier
        simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, hlt, ↓reduceDIte]
        exact h
    · refine ⟨univ, subset_univ _, ?_⟩
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, hlt, ↓reduceDIte]
      exact ((DifferentialGeometry.Geometry.continuous_metric_quadraticForm (H.initialMetric (Fin.last H.eventCount))).comp
        continuous_snd).continuousOn
  | cast i =>
    refine ⟨Ico (H.time i.castSucc) (H.time i.succ), ?_, ?_⟩
    · simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc]
      exact subset_rfl
    · have h := (H.event i).incoming.equation.smoothMetric.metricQuadratic_continuousOn_carrier
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]
      exact h

end Slab

section Terminal

theorem terminal_close (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
    {K : Set (H.event i).incoming.terminalRegularOpen} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ t ∈ Ioo d (H.time i.succ), ∀ x ∈ K,
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        ((H.event i).incoming.flow.metric t).inner x.1 v v ≤
            Real.exp ε * (H.event i).terminal.metric.inner x v v ∧
          (H.event i).terminal.metric.inner x v v ≤
            Real.exp ε * ((H.event i).incoming.flow.metric t).inner x.1 v v := by
  have hexp : Real.exp (-ε) < 1 := by
    have := Real.exp_lt_exp.mpr (show -ε < 0 by linarith)
    simpa using this
  obtain ⟨d, hd, hdd⟩ := (H.event i).terminal.converges K hK 0 (1 - Real.exp (-ε))
    (by linarith)
  refine ⟨d, hd, fun t ht x hx v => ?_⟩
  have hb := DifferentialGeometry.Geometry.Metric.inner_bounds_of_metricDerivNorm_le
    (H.event i).terminal.metric
    (((H.event i).incoming.flow.metric t).restrictOpen
      (H.event i).incoming.terminalRegularOpen) x (hdd t ht x hx).le v
  obtain ⟨hb1, hb2⟩ := hb
  have hnn : 0 ≤ (H.event i).terminal.metric.inner x v v := metric_inner_self_nonneg _ x v
  have h1 : 1 - (1 - Real.exp (-ε)) = Real.exp (-ε) := by ring
  rw [h1] at hb1
  change Real.exp (-ε) * (H.event i).terminal.metric.inner x v v ≤
    ((H.event i).incoming.flow.metric t).inner x.1 v v at hb1
  change ((H.event i).incoming.flow.metric t).inner x.1 v v ≤
    (1 + (1 - Real.exp (-ε))) * (H.event i).terminal.metric.inner x v v at hb2
  have h2 : 1 + (1 - Real.exp (-ε)) ≤ Real.exp ε := by
    have e1 := Real.add_one_le_exp ε
    have e2 := Real.add_one_le_exp (-ε)
    linarith
  have h3 : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  constructor
  · calc _ ≤ (1 + (1 - Real.exp (-ε))) * (H.event i).terminal.metric.inner x v v := hb2
      _ ≤ Real.exp ε * (H.event i).terminal.metric.inner x v v :=
        mul_le_mul_of_nonneg_right h2 hnn
  · have := mul_le_mul_of_nonneg_left hb1 (Real.exp_pos ε).le
    calc (H.event i).terminal.metric.inner x v v
        = Real.exp ε * Real.exp (-ε) * (H.event i).terminal.metric.inner x v v := by
          rw [h3, one_mul]
      _ = Real.exp ε * (Real.exp (-ε) * (H.event i).terminal.metric.inner x v v) := by ring
      _ ≤ _ := this

abbrev survPre (H : EventData.ObservedHistory.{u}) (Fs Ls : Fin (H.eventCount + 1)) (hFL : Fs ≤ Ls)
    (i : Fin H.eventCount) (hf : Fs ≤ i.castSucc) (hl : i.succ ≤ Ls) :
    H.backwardSurvivorDomain Fs Ls hFL → (H.stage i.castSucc).Carrier :=
  H.backwardSurvivorMap Fs Ls hFL i.castSucc hf (i.castSucc_lt_succ.le.trans hl)

abbrev survPost (H : EventData.ObservedHistory.{u}) (Fs Ls : Fin (H.eventCount + 1)) (hFL : Fs ≤ Ls)
    (i : Fin H.eventCount) (hf : Fs ≤ i.castSucc) (hl : i.succ ≤ Ls) :
    H.backwardSurvivorDomain Fs Ls hFL → (H.stage i.succ).Carrier :=
  H.backwardSurvivorMap Fs Ls hFL i.succ (hf.trans i.castSucc_lt_succ.le) hl

theorem left_event_close (H : EventData.ObservedHistory.{u}) (Fs Ls : Fin (H.eventCount + 1))
    (hFL : Fs ≤ Ls) (i : Fin H.eventCount) (hf : Fs ≤ i.castSucc) (hl : i.succ ≤ Ls)
    {K : Set (H.backwardSurvivorDomain Fs Ls hFL)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ t ∈ Ioo d (H.time i.succ), ∀ x ∈ K,
      ∀ u : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        ((H.event i).incoming.flow.metric t).inner (survPre H Fs Ls hFL i hf hl x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (survPre H Fs Ls hFL i hf hl) x u)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (survPre H Fs Ls hFL i hf hl) x u) ≤
          Real.exp ε * (H.initialMetric i.succ).inner (survPost H Fs Ls hFL i hf hl x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (survPost H Fs Ls hFL i hf hl) x u)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (survPost H Fs Ls hFL i hf hl) x u) ∧
        (H.initialMetric i.succ).inner (survPost H Fs Ls hFL i hf hl x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (survPost H Fs Ls hFL i hf hl) x u)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (survPost H Fs Ls hFL i hf hl) x u) ≤
          Real.exp ε * ((H.event i).incoming.flow.metric t).inner
            (survPre H Fs Ls hFL i hf hl x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (survPre H Fs Ls hFL i hf hl) x u)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (survPre H Fs Ls hFL i hf hl) x u) := by
  let T := H.backwardSurvivorTerminalMap Fs Ls hFL i hf hl
  have hTc : Continuous T :=
    (H.backwardSurvivorTerminalMap_isSmoothEmbedding Fs Ls hFL i hf hl).isEmbedding.continuous
  obtain ⟨d, hd, hdd⟩ := terminal_close H i (hK.image hTc) hε
  refine ⟨d, hd, fun t ht x hx u => ?_⟩
  have hTs : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ T :=
    (H.backwardSurvivorTerminalMap_isSmoothEmbedding Fs Ls hFL i hf hl).contMDiff
  have hmet := H.backwardSurvivorMap_metric_crossing Fs Ls hFL i hf hl x u u
  have hpre : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (survPre H Fs Ls hFL i hf hl) x u =
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel T x u := by
    have hcomp : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => (T y).1) x =
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Subtype.val :
          (H.event i).incoming.terminalRegularOpen → (H.stage i.castSucc).Carrier) (T x)).comp
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel T x) :=
      mfderiv_comp x (hasMFDerivAt_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) _ (T x)).mdifferentiableAt
        ((hTs x).mdifferentiableAt (by simp))
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => (T y).1) x u = _
    rw [hcomp, ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
  have hb := hdd t ht (T x) ⟨x, hx, rfl⟩ (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel T x u)
  rw [hmet, hpre]
  exact hb

end Terminal

section SameStage

theorem same_stage_close (H : EventData.ObservedHistory.{u}) (Fs Ls : Fin (H.eventCount + 1))
    (hFL : Fs ≤ Ls) (j : Fin (H.eventCount + 1)) (hfj : Fs ≤ j) (hjl : j ≤ Ls) {τ₀ : ℝ}
    (hτ : τ₀ ∈ H.stageDomain j) {K : Set (H.backwardSurvivorDomain Fs Ls hFL)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ H.stageDomain j, |t - τ₀| < δ → ∀ x ∈ K, ∀ u : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      (H.stageMetric j t).inner (H.backwardSurvivorMap Fs Ls hFL j hfj hjl x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorMap Fs Ls hFL j hfj hjl) x u)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorMap Fs Ls hFL j hfj hjl) x u) ≤
        Real.exp ε * (H.stageMetric j τ₀).inner (H.backwardSurvivorMap Fs Ls hFL j hfj hjl x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorMap Fs Ls hFL j hfj hjl) x u)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorMap Fs Ls hFL j hfj hjl) x u) ∧
      (H.stageMetric j τ₀).inner (H.backwardSurvivorMap Fs Ls hFL j hfj hjl x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorMap Fs Ls hFL j hfj hjl) x u)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorMap Fs Ls hFL j hfj hjl) x u) ≤
        Real.exp ε * (H.stageMetric j t).inner (H.backwardSurvivorMap Fs Ls hFL j hfj hjl x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorMap Fs Ls hFL j hfj hjl) x u)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorMap Fs Ls hFL j hfj hjl) x u) := by
  obtain ⟨A, hA, hcont⟩ := stageMetric_quad_continuousOn H j
  have hΦc : Continuous (H.backwardSurvivorMap Fs Ls hFL j hfj hjl) :=
    (H.backwardSurvivorMap_isLocalDiffeomorph Fs Ls hFL j hfj hjl).contMDiff.continuous
  obtain ⟨δ, hδ, hclose⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_eventually_quadratic_close_of_continuousOn
      (H.stageMetric j) A τ₀ (hA hτ) hcont (hK.image hΦc) hε
  exact ⟨δ, hδ, fun t ht hdt x hx u =>
    hclose t (hA ht) hdt (H.backwardSurvivorMap Fs Ls hFL j hfj hjl x) ⟨x, hx, rfl⟩
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorMap Fs Ls hFL j hfj hjl) x u)⟩

end SameStage

section Active

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem windowQuad_eq_of_active (T : ObservationTower P g) (N : ℕ)
    (Fs Ls : Fin ((T.history N).eventCount + 1)) (hFL : Fs ≤ Ls) (J : Set ℝ)
    (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (T.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (T.history N).horizon), t ∈ J →
      Fs ≤ (T.history N).activeStage ⟨t, h0, h1⟩ ∧ (T.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)
    (t : ℝ) (ht : t ∈ J) (x : (T.history N).backwardSurvivorDomain Fs Ls hFL)
    (u : TangentSpace (𝓡 3) x) (j : Fin ((T.history N).eventCount + 1))
    (hact : (T.history N).activeStage ⟨t, (hJh t ht).1, (hJh t ht).2⟩ = j)
    (hfj : Fs ≤ j) (hjl : j ≤ Ls) :
    windowQuad T N Fs Ls hFL J hJh hst t ht x u =
      ((T.history N).stageMetric j t).inner
        ((T.history N).backwardSurvivorMap Fs Ls hFL j hfj hjl x)
        (mfderiv (𝓡 3) (𝓡 3) ((T.history N).backwardSurvivorMap Fs Ls hFL j hfj hjl) x u)
        (mfderiv (𝓡 3) (𝓡 3) ((T.history N).backwardSurvivorMap Fs Ls hFL j hfj hjl) x u) := by
  subst hact
  exact windowQuad_eq T N Fs Ls hFL J hJh hst t ht x u

theorem window_quad_right_close (T : ObservationTower P g) (N : ℕ)
    (Fs Ls : Fin ((T.history N).eventCount + 1)) (hFL : Fs ≤ Ls) (J : Set ℝ)
    (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (T.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (T.history N).horizon), t ∈ J →
      Fs ≤ (T.history N).activeStage ⟨t, h0, h1⟩ ∧ (T.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)
    {τ₀ : ℝ} (hτ : τ₀ ∈ J) {K : Set ((T.history N).backwardSurvivorDomain Fs Ls hFL)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t (ht : t ∈ J), τ₀ ≤ t → |t - τ₀| < δ → ∀ x ∈ K, ∀ u : TangentSpace (𝓡 3) x,
      windowQuad T N Fs Ls hFL J hJh hst t ht x u ≤
          Real.exp ε * windowQuad T N Fs Ls hFL J hJh hst τ₀ hτ x u ∧
        windowQuad T N Fs Ls hFL J hJh hst τ₀ hτ x u ≤
          Real.exp ε * windowQuad T N Fs Ls hFL J hJh hst t ht x u := by
  have h0 := (hJh τ₀ hτ).1
  have h1 := (hJh τ₀ hτ).2
  have hstτ := hst τ₀ h0 h1 hτ
  have hmemτ : τ₀ ∈ (T.history N).stageDomain ((T.history N).activeStage ⟨τ₀, h0, h1⟩) :=
    (T.history N).activeStage_mem ⟨τ₀, h0, h1⟩
  obtain ⟨δR, hδR, hR⟩ := exists_right_const_activeStage (T.history N) h0 h1
  obtain ⟨δ1, hδ1, hc⟩ := same_stage_close (T.history N) Fs Ls hFL
    ((T.history N).activeStage ⟨τ₀, h0, h1⟩) hstτ.1 hstτ.2 hmemτ hK hε
  refine ⟨min δR δ1, lt_min hδR hδ1, fun t ht hle hdt x hx u => ?_⟩
  have h0' := (hJh t ht).1
  have h1' := (hJh t ht).2
  have hact : (T.history N).activeStage ⟨t, h0', h1'⟩ =
      (T.history N).activeStage ⟨τ₀, h0, h1⟩ := by
    apply hR t h0' h1' hle
    have := (abs_lt.mp hdt).2
    have := min_le_left δR δ1
    linarith
  have htmem : t ∈ (T.history N).stageDomain ((T.history N).activeStage ⟨τ₀, h0, h1⟩) := by
    have := (T.history N).activeStage_mem ⟨t, h0', h1'⟩
    rwa [hact] at this
  rw [windowQuad_eq_of_active T N Fs Ls hFL J hJh hst t ht x u _ hact hstτ.1 hstτ.2,
    windowQuad_eq_of_active T N Fs Ls hFL J hJh hst τ₀ hτ x u _ rfl hstτ.1 hstτ.2]
  exact hc t htmem (lt_of_lt_of_le hdt (min_le_right _ _)) x hx u

theorem activeStage_left_event (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ H.horizon) (ha : H.time i.castSucc < t) (hb : t < H.time i.succ) :
    H.activeStage ⟨t, h0, h1⟩ = i.castSucc := by
  apply le_antisymm
  · by_contra hcon
    have hlt : i.castSucc < H.activeStage ⟨t, h0, h1⟩ := lt_of_not_ge hcon
    have hsucc : i.succ ≤ H.activeStage ⟨t, h0, h1⟩ := Fin.castSucc_lt_iff_succ_le.mp hlt
    have h2 := H.time_strictMono.monotone hsucc
    have h3 := H.activeStage_time_le ⟨t, h0, h1⟩
    simp only at h3
    linarith
  · exact H.le_activeStage ⟨t, h0, h1⟩ i.castSucc ha.le

theorem window_quad_left_close (T : ObservationTower P g) (N : ℕ)
    (Fs Ls : Fin ((T.history N).eventCount + 1)) (hFL : Fs ≤ Ls) (J : Set ℝ)
    (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (T.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (T.history N).horizon), t ∈ J →
      Fs ≤ (T.history N).activeStage ⟨t, h0, h1⟩ ∧ (T.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)
    {τ₀ : ℝ} (hτ0 : 0 < τ₀) (hτ : τ₀ ∈ J) (hJo : IsOpen J)
    {K : Set ((T.history N).backwardSurvivorDomain Fs Ls hFL)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t (ht : t ∈ J), t < τ₀ → |t - τ₀| < δ → ∀ x ∈ K, ∀ u : TangentSpace (𝓡 3) x,
      windowQuad T N Fs Ls hFL J hJh hst t ht x u ≤
          Real.exp ε * windowQuad T N Fs Ls hFL J hJh hst τ₀ hτ x u ∧
        windowQuad T N Fs Ls hFL J hJh hst τ₀ hτ x u ≤
          Real.exp ε * windowQuad T N Fs Ls hFL J hJh hst t ht x u := by
  have h0 := (hJh τ₀ hτ).1
  have h1 := (hJh τ₀ hτ).2
  have hstτ := hst τ₀ h0 h1 hτ
  have hmemτ : τ₀ ∈ (T.history N).stageDomain ((T.history N).activeStage ⟨τ₀, h0, h1⟩) :=
    (T.history N).activeStage_mem ⟨τ₀, h0, h1⟩
  have htime : (T.history N).time ((T.history N).activeStage ⟨τ₀, h0, h1⟩) ≤ τ₀ :=
    (T.history N).activeStage_time_le ⟨τ₀, h0, h1⟩
  obtain ⟨δJ, hδJ, hball⟩ := Metric.isOpen_iff.mp hJo τ₀ hτ
  by_cases hB : (T.history N).time ((T.history N).activeStage ⟨τ₀, h0, h1⟩) = τ₀
  · have hj0 : (T.history N).activeStage ⟨τ₀, h0, h1⟩ ≠ 0 := by
      intro hz
      rw [hz, (T.history N).time_zero] at hB
      linarith
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj0
    have hactτ : (T.history N).activeStage ⟨τ₀, h0, h1⟩ = i.succ := hi.symm
    have hBi : (T.history N).time i.succ = τ₀ := by rw [← hactτ]; exact hB
    have hl : i.succ ≤ Ls := hactτ ▸ hstτ.2
    have hlt : (T.history N).time i.castSucc < τ₀ := by
      rw [← hBi]; exact (T.history N).time_strictMono i.castSucc_lt_succ
    have hf : Fs ≤ i.castSucc := by
      set t₁ : ℝ := max (τ₀ - δJ / 2) (((T.history N).time i.castSucc + τ₀) / 2) with ht₁
      have ht1a : (T.history N).time i.castSucc < t₁ :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have ht1b : t₁ < τ₀ := max_lt (by linarith) (by linarith)
      have ht1J : t₁ ∈ J := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor
        · have := le_max_left (τ₀ - δJ / 2) (((T.history N).time i.castSucc + τ₀) / 2)
          linarith
        · linarith)
      have hh := hst t₁ (hJh t₁ ht1J).1 (hJh t₁ ht1J).2 ht1J
      rw [activeStage_left_event (T.history N) i t₁ (hJh t₁ ht1J).1 (hJh t₁ ht1J).2 ht1a
        (hBi ▸ ht1b)] at hh
      exact hh.1
    have hlc : i.castSucc ≤ Ls := i.castSucc_lt_succ.le.trans hl
    obtain ⟨d, hd, hdd⟩ := left_event_close (T.history N) Fs Ls hFL i hf hl hK hε
    have hdlt : d < τ₀ := by rw [← hBi]; exact hd.2
    refine ⟨τ₀ - d, by linarith, fun t ht hlt' hdt x hx u => ?_⟩
    have htd : d < t := by have := (abs_lt.mp hdt).1; linarith
    have htmem : t ∈ Ioo d ((T.history N).time i.succ) := ⟨htd, hBi ▸ hlt'⟩
    have hact : (T.history N).activeStage ⟨t, (hJh t ht).1, (hJh t ht).2⟩ = i.castSucc :=
      activeStage_left_event (T.history N) i t (hJh t ht).1 (hJh t ht).2
        (lt_of_le_of_lt hd.1 htd) htmem.2
    rw [windowQuad_eq_of_active T N Fs Ls hFL J hJh hst t ht x u _ hact hf hlc,
      windowQuad_eq_of_active T N Fs Ls hFL J hJh hst τ₀ hτ x u _ hactτ
        (hf.trans i.castSucc_lt_succ.le) hl]
    have e : (T.history N).stageMetric i.succ τ₀ = (T.history N).initialMetric i.succ := by
      have := EventData.ObservedHistory.stageMetric_initial (T.history N) i.succ
      rwa [hBi] at this
    rw [e, EventData.ObservedHistory.stageMetric_castSucc]
    exact hdd t htmem x hx u
  · have hlt : (T.history N).time ((T.history N).activeStage ⟨τ₀, h0, h1⟩) < τ₀ :=
      lt_of_le_of_ne htime hB
    obtain ⟨δ1, hδ1, hc⟩ := same_stage_close (T.history N) Fs Ls hFL
      ((T.history N).activeStage ⟨τ₀, h0, h1⟩) hstτ.1 hstτ.2 hmemτ hK hε
    refine ⟨min δ1 (τ₀ - (T.history N).time ((T.history N).activeStage ⟨τ₀, h0, h1⟩)),
      lt_min hδ1 (by linarith), fun t ht hlt' hdt x hx u => ?_⟩
    have h0' := (hJh t ht).1
    have h1' := (hJh t ht).2
    have hta : (T.history N).time ((T.history N).activeStage ⟨τ₀, h0, h1⟩) < t := by
      have := (abs_lt.mp hdt).1
      have := min_le_right δ1 (τ₀ - (T.history N).time ((T.history N).activeStage ⟨τ₀, h0, h1⟩))
      linarith
    have hact : (T.history N).activeStage ⟨t, h0', h1'⟩ =
        (T.history N).activeStage ⟨τ₀, h0, h1⟩ :=
      le_antisymm ((T.history N).activeStage_mono (a := ⟨t, h0', h1'⟩) (b := ⟨τ₀, h0, h1⟩)
        hlt'.le) ((T.history N).le_activeStage ⟨t, h0', h1'⟩ _ hta.le)
    have htmem : t ∈ (T.history N).stageDomain ((T.history N).activeStage ⟨τ₀, h0, h1⟩) := by
      have := (T.history N).activeStage_mem ⟨t, h0', h1'⟩
      rwa [hact] at this
    rw [windowQuad_eq_of_active T N Fs Ls hFL J hJh hst t ht x u _ hact hstτ.1 hstτ.2,
      windowQuad_eq_of_active T N Fs Ls hFL J hJh hst τ₀ hτ x u _ rfl hstτ.1 hstτ.2]
    exact hc t htmem (lt_of_lt_of_le hdt (min_le_left _ _)) x hx u

theorem window_quad_close (T : ObservationTower P g) (N : ℕ)
    (Fs Ls : Fin ((T.history N).eventCount + 1)) (hFL : Fs ≤ Ls) (J : Set ℝ)
    (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (T.history N).horizon)
    (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (T.history N).horizon), t ∈ J →
      Fs ≤ (T.history N).activeStage ⟨t, h0, h1⟩ ∧ (T.history N).activeStage ⟨t, h0, h1⟩ ≤ Ls)
    {τ₀ : ℝ} (hτ0 : 0 < τ₀) (hτ : τ₀ ∈ J) (hJo : IsOpen J)
    {K : Set ((T.history N).backwardSurvivorDomain Fs Ls hFL)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t (ht : t ∈ J), |t - τ₀| < δ → ∀ x ∈ K, ∀ u : TangentSpace (𝓡 3) x,
      windowQuad T N Fs Ls hFL J hJh hst t ht x u ≤
          Real.exp ε * windowQuad T N Fs Ls hFL J hJh hst τ₀ hτ x u ∧
        windowQuad T N Fs Ls hFL J hJh hst τ₀ hτ x u ≤
          Real.exp ε * windowQuad T N Fs Ls hFL J hJh hst t ht x u := by
  obtain ⟨δL, hδL, hL⟩ := window_quad_left_close T N Fs Ls hFL J hJh hst hτ0 hτ hJo hK hε
  obtain ⟨δR, hδR, hR⟩ := window_quad_right_close T N Fs Ls hFL J hJh hst hτ hK hε
  refine ⟨min δL δR, lt_min hδL hδR, fun t ht hdt x hx u => ?_⟩
  rcases lt_or_ge t τ₀ with hlt | hge
  · exact hL t ht hlt (lt_of_lt_of_le hdt (min_le_left _ _)) x hx u
  · exact hR t ht hge (lt_of_lt_of_le hdt (min_le_right _ _)) x hx u

end Active

end DifferentialGeometry.RicciFlow.LongTime
