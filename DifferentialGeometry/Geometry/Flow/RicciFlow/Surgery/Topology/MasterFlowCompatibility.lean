module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep
public import DifferentialGeometry.Geometry.Bundle.TangentSpace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AbsoluteContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
public import DifferentialGeometry.Geometry.Metric.Conformal.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

structure MasterFlow (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (J₁ J₂ : Set ℝ)
    (f₁ f₂ : ℝ → P.Metric) where
  metric : ℝ → P.Metric
  metric_eq_left : ∀ τ ∈ J₁, metric τ = f₁ τ
  metric_eq_right : ∀ τ ∈ J₂, metric τ = f₂ τ

namespace MasterFlow

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {J₁ J₂ : Set ℝ} {f₁ f₂ : ℝ → P.Metric}

theorem eq_of_mem (F : MasterFlow P J₁ J₂ f₁ f₂) {τ : ℝ}
    (h₁ : τ ∈ J₁) (h₂ : τ ∈ J₂) :
    f₁ τ = f₂ τ :=
  (F.metric_eq_left τ h₁).symm.trans (F.metric_eq_right τ h₂)

theorem not_nonempty_of_ne {τ : ℝ} (h₁ : τ ∈ J₁) (h₂ : τ ∈ J₂)
    (h : f₁ τ ≠ f₂ τ) :
    ¬ Nonempty (MasterFlow P J₁ J₂ f₁ f₂) :=
  fun ⟨F⟩ => h (F.eq_of_mem (τ := τ) h₁ h₂)

end MasterFlow

def masterFlowOfAgree {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {J₁ J₂ : Set ℝ}
    {f₁ f₂ : ℝ → P.Metric} (h : ∀ τ ∈ J₁, τ ∈ J₂ → f₁ τ = f₂ τ) :
    MasterFlow P J₁ J₂ f₁ f₂ := by
  classical
  exact
    { metric := fun τ => if τ ∈ J₁ then f₁ τ else f₂ τ
      metric_eq_left := fun τ hτ => ite_eq_left hτ
      metric_eq_right := fun τ hτ => by
        by_cases h₁ : τ ∈ J₁
        · rw [ite_eq_left h₁]
          exact h τ h₁ hτ
        · rw [ite_eq_right h₁] }

theorem nonempty_masterFlow_iff {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {J₁ J₂ : Set ℝ}
    {f₁ f₂ : ℝ → P.Metric} :
    Nonempty (MasterFlow P J₁ J₂ f₁ f₂) ↔
      ∀ τ ∈ J₁, τ ∈ J₂ → f₁ τ = f₂ τ :=
  ⟨fun ⟨F⟩ τ h₁ h₂ => F.eq_of_mem (τ := τ) h₁ h₂,
    fun h => ⟨masterFlowOfAgree h⟩⟩

namespace ObservedHistory

variable {H : EventData.ObservedHistory.{u}}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.stageMetric_last_of_lt {h : H.time (Fin.last H.eventCount) < H.horizon} (τ : ℝ) :
    H.stageMetric (Fin.last H.eventCount) τ =
      (H.finalSlab h).flow.metric τ := by
  rw [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left h]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.stageMetric_last_of_le (h : H.horizon ≤ H.time (Fin.last H.eventCount)) (τ : ℝ) :
    H.stageMetric (Fin.last H.eventCount) τ = H.initialMetric (Fin.last H.eventCount) := by
  rw [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_right (not_lt.mpr h)]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.mem_stageDomain_last (H : EventData.ObservedHistory.{u}) (τ : ℝ) :
    τ ∈ H.stageDomain (Fin.last H.eventCount) ↔
      τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon := by
  rw [EventData.ObservedHistory.stageDomain, Fin.lastCases_last]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.restrict_time_last (K : EventData.ObservedHistory.{u}) (b : Icc (0 : ℝ) K.horizon)
    (hb : K.activeStage b = Fin.last K.eventCount) :
    (K.restrict b).time (Fin.last (K.restrict b).eventCount) = K.time (Fin.last K.eventCount) := by
  have h := EventData.ObservedHistory.restrict_time_apply K b (Fin.last ((K.activeStage b).val))
  exact h.trans (congrArg K.time (Fin.ext (by simp [hb])))

end ObservedHistory

namespace RetainedCoreHistory

abbrev eventMasterFlow (H : RetainedCoreHistory.{u}) {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s) :=
  MasterFlow (H.stage (Fin.last H.eventCount))
    (Icc (H.time (Fin.last H.eventCount)) s)
    (Icc (H.time (Fin.last H.eventCount)) H.horizon)
    E.incoming.flow.metric (fun τ => (H.toHistory).stageMetric (Fin.last H.eventCount) τ)

theorem appendEventCompatible_of_masterFlow (H : RetainedCoreHistory.{u})
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (F : H.eventMasterFlow E)
    (hle : H.horizon ≤ s) : H.appendEventCompatible E := by
  intro hh τ hτ
  exact (F.metric_eq_left τ ⟨hτ.1, hτ.2.trans hle⟩).symm.trans
    ((F.metric_eq_right τ hτ).trans
      (EventData.ObservedHistory.stageMetric_last_of_lt (H := H.toHistory) (h := hh) τ))

theorem exists_eventMasterFlow_of_appendEventCompatible (H : RetainedCoreHistory.{u})
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hne : H.time (Fin.last H.eventCount) < H.horizon)
    (hc : H.appendEventCompatible E) : Nonempty (H.eventMasterFlow E) := by
  refine ⟨masterFlowOfAgree ?_⟩
  intro τ _ h₂
  rw [EventData.ObservedHistory.stageMetric_last_of_lt (H := H.toHistory) (h := hne) τ]
  exact hc hne τ h₂

theorem appendEventCompatible_iff_nonempty_eventMasterFlow (H : RetainedCoreHistory.{u})
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hne : H.time (Fin.last H.eventCount) < H.horizon) (hle : H.horizon ≤ s) :
    H.appendEventCompatible E ↔ Nonempty (H.eventMasterFlow E) :=
  ⟨exists_eventMasterFlow_of_appendEventCompatible H E hne,
    fun ⟨F⟩ => appendEventCompatible_of_masterFlow H E F hle⟩

theorem exists_eventMasterFlow_of_time_eq_horizon (H : RetainedCoreHistory.{u})
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (htime : H.time (Fin.last H.eventCount) = H.horizon) :
    Nonempty (H.eventMasterFlow E) := by
  refine ⟨masterFlowOfAgree ?_⟩
  intro τ _ h₂
  have hτ : τ = H.time (Fin.last H.eventCount) := le_antisymm (htime ▸ h₂.2) h₂.1
  subst hτ
  exact hinit.trans (EventData.ObservedHistory.stageMetric_last_of_le (H := H.toHistory)
    (h := le_of_eq htime.symm) (H.time (Fin.last H.eventCount))).symm

theorem exists_eventMasterFlow_atZero (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ} (E : RetainedCoreEvent P Q 0 s)
    (hinit : E.incoming.flow.metric 0 = g) :
    Nonempty ((RetainedCoreHistory.atZero P g).eventMasterFlow E) :=
  exists_eventMasterFlow_of_time_eq_horizon (RetainedCoreHistory.atZero P g) E hinit rfl

abbrev horizonMasterFlow (H : RetainedCoreHistory.{u}) (T : ℝ)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T) :=
  MasterFlow (H.stage (Fin.last H.eventCount))
    (Icc (H.time (Fin.last H.eventCount)) T)
    (Icc (H.time (Fin.last H.eventCount)) H.horizon)
    S.flow.metric (fun τ => (H.toHistory).stageMetric (Fin.last H.eventCount) τ)

def extendHorizonCompatible (H : RetainedCoreHistory.{u}) (T : ℝ)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T) : Prop :=
  ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon,
    S.flow.metric τ = (H.toHistory).stageMetric (Fin.last H.eventCount) τ

theorem exists_horizonMasterFlow_iff_extendHorizonCompatible (H : RetainedCoreHistory.{u}) (T : ℝ)
    (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T) :
    Nonempty (H.horizonMasterFlow T S) ↔ H.extendHorizonCompatible T S := by
  rw [nonempty_masterFlow_iff]
  constructor
  · intro h τ hτ
    exact h τ ⟨hτ.1, hτ.2.trans hT⟩ hτ
  · intro h τ _ h₂
    exact h τ h₂

theorem exists_horizonMasterFlow_of_extendHorizonCompatible (H : RetainedCoreHistory.{u}) (T : ℝ)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hcompat : H.extendHorizonCompatible T S) : Nonempty (H.horizonMasterFlow T S) :=
  ⟨masterFlowOfAgree fun τ _ h₂ => hcompat τ h₂⟩

theorem extendHorizonCompatible_of_time_eq_horizon (H : RetainedCoreHistory.{u}) (T : ℝ)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (htime : H.time (Fin.last H.eventCount) = H.horizon) : H.extendHorizonCompatible T S := by
  intro τ hτ
  have hτeq : τ = H.time (Fin.last H.eventCount) := le_antisymm (htime ▸ hτ.2) hτ.1
  subst hτeq
  exact hS.trans (EventData.ObservedHistory.stageMetric_last_of_le (H := H.toHistory)
    (h := le_of_eq htime.symm) (H.time (Fin.last H.eventCount))).symm

theorem exists_horizonMasterFlow_finalSlab (H : RetainedCoreHistory.{u})
    (hh : H.time (Fin.last H.eventCount) < H.horizon) :
    Nonempty (H.horizonMasterFlow H.horizon (H.finalSlab hh)) :=
  exists_horizonMasterFlow_of_extendHorizonCompatible H H.horizon (H.finalSlab hh)
    fun τ _ => (EventData.ObservedHistory.stageMetric_last_of_lt (H := H.toHistory) (h := hh) τ).symm

theorem toHistory_extendHorizon_horizon (H : RetainedCoreHistory.{u}) (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.extendHorizon T hT S hS).toHistory.horizon = T := rfl

theorem extendHorizon_stageMetric_last (H : RetainedCoreHistory.{u}) (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hcompat : H.extendHorizonCompatible T S) {τ : ℝ}
    (hτ : τ ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon) :
    (H.extendHorizon T hT S hS).toHistory.stageMetric (Fin.last H.eventCount) τ =
      H.toHistory.stageMetric (Fin.last H.eventCount) τ := by
  by_cases hlt : H.time (Fin.last H.eventCount) < H.horizon
  · exact (EventData.ObservedHistory.stageMetric_last_of_lt
        (H := (H.extendHorizon T hT S hS).toHistory) (h := hlt.trans_le hT) τ).trans
      (hcompat τ hτ)
  · have hle : H.horizon ≤ H.time (Fin.last H.eventCount) := not_lt.mp hlt
    have hτeq : τ = H.time (Fin.last H.eventCount) := le_antisymm (hτ.2.trans hle) hτ.1
    subst hτeq
    have hR := EventData.ObservedHistory.stageMetric_last_of_le (H := H.toHistory) (h := hle)
      (H.time (Fin.last H.eventCount))
    rw [hR]
    by_cases hT' : H.time (Fin.last H.eventCount) < T
    · exact (EventData.ObservedHistory.stageMetric_last_of_lt
          (H := (H.extendHorizon T hT S hS).toHistory) (h := hT')
          (H.time (Fin.last H.eventCount))).trans
        ((hcompat (H.time (Fin.last H.eventCount)) ⟨le_rfl, H.time_le_horizon⟩).trans hR)
    · exact EventData.ObservedHistory.stageMetric_last_of_le
        (H := (H.extendHorizon T hT S hS).toHistory) (h := not_lt.mp hT')
        (H.time (Fin.last H.eventCount))

theorem extendHorizon_restrict_samePresentation (H : RetainedCoreHistory.{u}) (T : ℝ)
    (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hcompat : H.extendHorizonCompatible T S)
    (b : Icc (0 : ℝ) (H.extendHorizon T hT S hS).toHistory.horizon) (hb : b.1 = H.horizon) :
    (((H.extendHorizon T hT S hS).toHistory).restrict b).SamePresentation H.toHistory := by
  let E := (H.extendHorizon T hT S hS).toHistory
  have ha : E.activeStage b = Fin.last H.eventCount := by
    refine E.activeStage_eq_of_maximal b _ ?_ (fun _ _ => Fin.le_last _)
    rw [hb]
    exact H.time_le_horizon
  have hc : (E.restrict b).eventCount = H.eventCount := congrArg Fin.val ha
  let castE : Fin ((E.restrict b).eventCount) → Fin E.eventCount :=
    Fin.castLE (Nat.le_of_lt_succ (E.activeStage b).isLt)
  refine {
    horizon_eq := ?_
    count_eq := hc
    time_eq := fun _ => rfl
    stage_eq := fun _ => rfl
    initialMetric_heq := fun _ => HEq.rfl
    event_eq := fun _ => EventData.MetricCutCapEvent.SamePresentation.refl _
    metric_heq := ?_ }
  · rw [EventData.ObservedHistory.restrict_horizon, hb]
  intro j t ht
  refine (E.restrict_stageMetric b j t ht).trans ?_
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · change HEq (E.stageMetric ((castE i).castSucc) t)
      (H.toHistory.stageMetric ((Fin.cast hc i).castSucc) t)
    exact (heq_of_eq (EventData.ObservedHistory.stageMetric_castSucc_apply (H := E) (castE i) t)).trans
      (heq_of_eq (EventData.ObservedHistory.stageMetric_castSucc_apply (H := H.toHistory)
        (Fin.cast hc i) t)).symm
  · have hidxE : Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (E.activeStage b).isLt) 1)
        (Fin.last (E.restrict b).eventCount) =
        (Fin.last H.eventCount : Fin (E.eventCount + 1)) := by
      refine Fin.ext ?_
      have h1 : (Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (E.activeStage b).isLt) 1)
          (Fin.last (E.restrict b).eventCount)).val = (E.restrict b).eventCount := rfl
      have h2 : ((Fin.last H.eventCount : Fin (E.eventCount + 1))).val = H.eventCount := rfl
      rw [h1, h2, hc]
    have hidxH : Fin.cast (congrArg (· + 1) hc) (Fin.last (E.restrict b).eventCount)
        = Fin.last H.eventCount := by
      refine Fin.ext ?_
      have h1 : (Fin.cast (congrArg (· + 1) hc)
          (Fin.last (E.restrict b).eventCount)).val = (E.restrict b).eventCount := rfl
      have h2 : (Fin.last H.eventCount).val = H.eventCount := rfl
      rw [h1, h2, hc]
    rw [hidxE, hidxH]
    have hmem : t ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon := by
      have h1 : t ∈ Icc ((E.restrict b).time (Fin.last (E.restrict b).eventCount))
          (E.restrict b).horizon :=
        (EventData.ObservedHistory.mem_stageDomain_last (E.restrict b) t).mp ht
      rw [EventData.ObservedHistory.restrict_horizon, hb] at h1
      have hEtime : E.time = H.time := rfl
      have ht' := EventData.ObservedHistory.restrict_time_last E b ha
      rw [hEtime] at ht'
      exact ⟨show H.time (Fin.last H.eventCount) ≤ t from (le_of_eq ht'.symm).trans h1.1,
        show t ≤ H.horizon from h1.2⟩
    exact heq_of_eq (extendHorizon_stageMetric_last H T hT S hS hcompat hmem)

theorem extendHorizon_isPrefixOf (H : RetainedCoreHistory.{u}) (T : ℝ) (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hcompat : H.extendHorizonCompatible T S) :
    H.toHistory.IsPrefixOf (H.extendHorizon T hT S hS).toHistory :=
  ⟨hT.trans (le_of_eq (toHistory_extendHorizon_horizon H T hT S hS).symm),
    extendHorizon_restrict_samePresentation H T hT S hS hcompat
      (⟨H.horizon, H.horizon_nonneg,
        hT.trans (le_of_eq (toHistory_extendHorizon_horizon H T hT S hS).symm)⟩ :
        Icc (0 : ℝ) (H.extendHorizon T hT S hS).toHistory.horizon) rfl⟩

theorem appendEvent_extendHorizon_successor (H : RetainedCoreHistory.{u})
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s T : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.metric
      (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (hhor : H.horizon < s) (hT : s ≤ T)
    (S : ((H.appendEvent hs E hinit).stage
        (Fin.last (H.appendEvent hs E hinit).eventCount)).ClosedSlab
      ((H.appendEvent hs E hinit).time (Fin.last (H.appendEvent hs E hinit).eventCount)) T)
    (hS : S.flow.metric ((H.appendEvent hs E hinit).time
        (Fin.last (H.appendEvent hs E hinit).eventCount)) =
      (H.appendEvent hs E hinit).initialMetric (Fin.last (H.appendEvent hs E hinit).eventCount))
    (hcompat : H.appendEventCompatible E)
    (hslab : (H.appendEvent hs E hinit).extendHorizonCompatible T S) :
    (((H.appendEvent hs E hinit).extendHorizon T hT S hS).toHistory.restrict
      ⟨H.horizon, H.horizon_nonneg, hhor.le.trans hT⟩).SamePresentation H.toHistory :=
  ((appendEvent_isPrefixOf H hs E hinit hhor hcompat).trans
    (extendHorizon_isPrefixOf (H.appendEvent hs E hinit) T hT S hS hslab)).presentation

theorem conformalMetric_const_one_ne (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (p : P.Carrier) :
    DifferentialGeometry.conformalMetric g (ContMDiffMap.const (1 : ℝ)) ≠ g := by
  have hfin : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≠ 0
    rw [finrank_euclideanSpace_fin]
    norm_num⟩
  obtain ⟨v, hv⟩ := @DifferentialGeometry.exists_tangentVector_ne_zero DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace _ _
    DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace _ DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier _ _ hfin p
  intro h
  have hpos := g.pos p v hv
  have h2 : Real.exp 2 * g.inner p v v = g.inner p v v := by
    have h3 := congrArg (fun m : P.Metric => m.inner p v v) h
    rw [DifferentialGeometry.conformalMetric_inner] at h3
    have h4 : ((ContMDiffMap.const (1 : ℝ) : C^∞⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, P.Carrier; ℝ⟯)) p = 1 := rfl
    rw [h4, mul_one] at h3
    exact h3
  have h4 : Real.exp 2 = 1 :=
    mul_right_cancel₀ (ne_of_gt hpos) (by rw [h2, one_mul])
  have h5 : (2 : ℝ) = 0 := by
    have := congrArg Real.log h4
    rw [Real.log_exp, Real.log_one] at this
    exact this
  norm_num at h5

theorem not_nonempty_masterFlow_conformalMetric_const_one (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    (g : P.Metric) (p : P.Carrier) :
    ¬ Nonempty (MasterFlow P Set.univ Set.univ
      (fun _ => DifferentialGeometry.conformalMetric g (ContMDiffMap.const (1 : ℝ)))
      (fun _ => g)) :=
  MasterFlow.not_nonempty_of_ne (Set.mem_univ 0) (Set.mem_univ 0)
    (conformalMetric_const_one_ne P g p)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
universe u
variable (H : RetainedCoreHistory.{u})

private theorem stageMetric_cast_eq (A : RetainedCoreHistory.{u}) (i : Fin A.eventCount) (v : ℝ) :
    A.toHistory.stageMetric i.castSucc v = (A.coreEvent i).toMetricCutCapEvent.incoming.flow.metric v := by
  simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]

theorem stageMetric_closedPrefixes_eq
    {s t u : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (ht : H.horizon < t) (hu : H.horizon < u) (hts : t < s) (hus : u < s)
    (j : Fin (H.eventCount + 1)) (v : ℝ) :
    (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) hts) hinit).toHistory.stageMetric j v =
      (H.extendHorizon u hu.le (G.closedPrefix u (H.time_le_horizon.trans_lt hu) hus) hinit).toHistory.stageMetric j v := by
  let A := H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) hts) hinit
  let U := H.extendHorizon u hu.le (G.closedPrefix u (H.time_le_horizon.trans_lt hu) hus) hinit
  change A.toHistory.stageMetric j v = U.toHistory.stageMetric j v
  cases j using Fin.lastCases with
  | last =>
    exact (A.toHistory.stageMetric_last_of_lt (h := H.time_le_horizon.trans_lt ht) v).trans
      (U.toHistory.stageMetric_last_of_lt (h := H.time_le_horizon.trans_lt hu) v).symm
  | cast i =>
    exact (stageMetric_cast_eq A i v).trans (stageMetric_cast_eq U i v).symm

theorem isParabolicallyRmControlledBall_closedPrefixes_iff
    {s t u : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (ht : H.horizon < t) (htu : t ≤ u) (hus : u < s)
    (time : Icc (0 : ℝ) t) (r : ℝ) :
    let htstart := H.time_le_horizon.trans_lt ht
    let hustart := htstart.trans_le htu
    let A := H.extendHorizon t ht.le (G.closedPrefix t htstart (htu.trans_lt hus)) hinit
    let U := H.extendHorizon u (ht.le.trans htu) (G.closedPrefix u hustart hus) hinit
    let time' : Icc (0 : ℝ) u := ⟨time.val, time.property.1, time.property.2.trans htu⟩
    ∀ p : (A.toHistory.stageAt time).Carrier,
      A.toHistory.isParabolicallyRmControlledBall time p r ↔
        U.toHistory.isParabolicallyRmControlledBall time' p r := by
  intro htstart hustart A U time' p
  have hmetric (j : Fin (H.eventCount + 1)) (v : ℝ) :
      A.toHistory.stageMetric j v = U.toHistory.stageMetric j v :=
    stageMetric_closedPrefixes_eq H G hinit ht (ht.trans_le htu) (htu.trans_lt hus) hus j v
  constructor
  · intro hball
    obtain ⟨hr, a, hat, ha, htrace⟩ := hball
    let a' : Icc (0 : ℝ) u := ⟨a.val, a.property.1, a.property.2.trans htu⟩
    refine ⟨hr, a', hat, ha, ?_⟩
    intro x hx
    have hx' : x ∈ riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) p r := by
      change x ∈ riemannianBallOf (U.toHistory.stageMetric (A.toHistory.activeStage time) time.val) p r at hx
      rw [← hmetric (A.toHistory.activeStage time) time.val] at hx
      exact hx
    obtain ⟨B, hB⟩ := htrace x hx'
    let B' : BackwardPointTrace U.toHistory (U.toHistory.activeStage a')
        (U.toHistory.activeStage time') (U.toHistory.activeStage_mono hat) x :=
      ⟨B.point, B.endpoint_eq, B.crossing⟩
    refine ⟨B', ?_, ?_⟩
    · intro v hav hvt
      let w : Icc (0 : ℝ) t := ⟨v.val, v.property.1, (show v.val ≤ time.val from hvt).trans time.property.2⟩
      have hh := hB.1 w hav hvt
      change r ^ 4 * normSq0S (U.toHistory.stageMetric (A.toHistory.activeStage w) w.val)
        (B.point (A.toHistory.activeStage w) (A.toHistory.activeStage_mono hav)
          (A.toHistory.activeStage_mono hvt)) 4
        (metricRm04At (U.toHistory.stageMetric (A.toHistory.activeStage w) w.val)
          (B.point (A.toHistory.activeStage w) (A.toHistory.activeStage_mono hav)
            (A.toHistory.activeStage_mono hvt))) ≤ 1
      rw [← hmetric (A.toHistory.activeStage w) w.val]
      exact hh
    · intro i hfi hil
      exact hB.2 i hfi hil
  · intro hball
    obtain ⟨hr, a', hat, ha, htrace⟩ := hball
    let a : Icc (0 : ℝ) t :=
      ⟨a'.val, a'.property.1, (show a'.val ≤ time.val from hat).trans time.property.2⟩
    refine ⟨hr, a, hat, ha, ?_⟩
    intro x hx
    have hx' : x ∈ riemannianBallOf (U.toHistory.stageMetric (U.toHistory.activeStage time') time') p r := by
      change x ∈ riemannianBallOf (U.toHistory.stageMetric (A.toHistory.activeStage time) time.val) p r
      rw [← hmetric (A.toHistory.activeStage time) time.val]
      exact hx
    obtain ⟨B, hB⟩ := htrace x hx'
    let B' : BackwardPointTrace A.toHistory (A.toHistory.activeStage a)
        (A.toHistory.activeStage time) (A.toHistory.activeStage_mono hat) x :=
      ⟨B.point, B.endpoint_eq, B.crossing⟩
    refine ⟨B', ?_, ?_⟩
    · intro v hav hvt
      let w : Icc (0 : ℝ) u := ⟨v.val, v.property.1, v.property.2.trans htu⟩
      have hh := hB.1 w hav hvt
      change r ^ 4 * normSq0S (A.toHistory.stageMetric (U.toHistory.activeStage w) w.val)
        (B.point (U.toHistory.activeStage w) (U.toHistory.activeStage_mono hav)
          (U.toHistory.activeStage_mono hvt)) 4
        (metricRm04At (A.toHistory.stageMetric (U.toHistory.activeStage w) w.val)
          (B.point (U.toHistory.activeStage w) (U.toHistory.activeStage_mono hav)
            (U.toHistory.activeStage_mono hvt))) ≤ 1
      rw [hmetric (U.toHistory.activeStage w) w.val]
      exact hh
    · intro i hfi hil
      exact hB.2 i hfi hil

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

private theorem stageDomain_last_eq (A : RetainedCoreHistory.{u}) :
    A.toHistory.stageDomain (Fin.last A.eventCount) = Icc (A.time (Fin.last A.eventCount)) A.horizon := by
  simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last]

private theorem stageDomain_cast_eq (A : RetainedCoreHistory.{u}) (i : Fin A.eventCount) :
    A.toHistory.stageDomain i.castSucc = Ico (A.time i.castSucc) (A.time i.succ) := by
  simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc]

private theorem stageEndTime_last_eq (A : RetainedCoreHistory.{u}) :
    A.toHistory.stageEndTime (Fin.last A.eventCount) = A.horizon := by
  simp only [EventData.ObservedHistory.stageEndTime, Fin.lastCases_last]

private theorem stageEndTime_cast_eq (A : RetainedCoreHistory.{u}) (i : Fin A.eventCount) :
    A.toHistory.stageEndTime i.castSucc = A.time i.succ := by
  simp only [EventData.ObservedHistory.stageEndTime, Fin.lastCases_castSucc]

variable (H : RetainedCoreHistory.{u}) {s t u : ℝ}
  (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
  (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
  (ht : H.horizon < t) (htu : t ≤ u) (hus : u < s)

private theorem incoming_prefix_stageDomain_eq (j : Fin (H.eventCount + 1)) {v : ℝ} (hv : v ≤ t) :
    v ∈ (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.stageDomain j ↔ v ∈ (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.stageDomain j := by
  let A := H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit
  let U := H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit
  change v ∈ A.toHistory.stageDomain j ↔ v ∈ U.toHistory.stageDomain j
  cases j using Fin.lastCases with
  | last =>
    have hA := (congrArg (fun V : Set ℝ => v ∈ V) (stageDomain_last_eq A)).to_iff
    have hU := (congrArg (fun V : Set ℝ => v ∈ V) (stageDomain_last_eq U)).to_iff
    exact hA.trans ((show (H.time (Fin.last H.eventCount) ≤ v ∧ v ≤ t) ↔
      (H.time (Fin.last H.eventCount) ≤ v ∧ v ≤ u) from
        ⟨fun h => ⟨h.1, hv.trans htu⟩, fun h => ⟨h.1, hv⟩⟩).trans hU.symm)
  | cast i =>
    exact (congrArg (fun V : Set ℝ => v ∈ V)
      ((stageDomain_cast_eq A i).trans (stageDomain_cast_eq U i).symm)).to_iff

private theorem incoming_prefix_stage_upper_eq (j : Fin (H.eventCount + 1)) {v : ℝ} (hv : v ≤ t) :
    v ∈ Icc ((H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.time j) ((H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.stageEndTime j) ↔ v ∈ Icc ((H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.time j) ((H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.stageEndTime j) := by
  let A := H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit
  let U := H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit
  change v ∈ Icc (A.toHistory.time j) (A.toHistory.stageEndTime j) ↔
    v ∈ Icc (U.toHistory.time j) (U.toHistory.stageEndTime j)
  cases j using Fin.lastCases with
  | last =>
    have hA := (congrArg (fun z : ℝ => v ∈ Icc (H.time (Fin.last H.eventCount)) z)
      (stageEndTime_last_eq A)).to_iff
    have hU := (congrArg (fun z : ℝ => v ∈ Icc (H.time (Fin.last H.eventCount)) z)
      (stageEndTime_last_eq U)).to_iff
    exact hA.trans ((show (H.time (Fin.last H.eventCount) ≤ v ∧ v ≤ t) ↔
      (H.time (Fin.last H.eventCount) ≤ v ∧ v ≤ u) from
        ⟨fun h => ⟨h.1, hv.trans htu⟩, fun h => ⟨h.1, hv⟩⟩).trans hU.symm)
  | cast i =>
    exact (congrArg (fun z : ℝ => v ∈ Icc (H.time i.castSucc) z)
      ((stageEndTime_cast_eq A i).trans (stageEndTime_cast_eq U i).symm)).to_iff

private theorem incoming_prefix_regularizedStageStart_eq (T a : ℝ)
    (hclock : T - a ^ 2 ≤ t) (j : Fin (H.eventCount + 1)) :
    (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedStageStart T a j = (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedStageStart T a j := by
  let A := H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit
  let U := H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit
  change A.toHistory.regularizedStageStart T a j = U.toHistory.regularizedStageStart T a j
  cases j using Fin.lastCases with
  | last =>
    exact (congrArg (fun z : ℝ => Real.sqrt (T - min (T - a ^ 2) z)) (stageEndTime_last_eq A)).trans
      ((show Real.sqrt (T - min (T - a ^ 2) t) = Real.sqrt (T - min (T - a ^ 2) u) by
        rw [min_eq_left hclock, min_eq_left (hclock.trans htu)]).trans
          (congrArg (fun z : ℝ => Real.sqrt (T - min (T - a ^ 2) z)) (stageEndTime_last_eq U)).symm)
  | cast i =>
    exact congrArg (fun z : ℝ => Real.sqrt (T - min (T - a ^ 2) z))
      ((stageEndTime_cast_eq A i).trans (stageEndTime_cast_eq U i).symm)

private theorem incoming_prefix_stageRegularizedLagrangian_eq (j : Fin (H.eventCount + 1))
    (T : ℝ) (α : ℝ → (H.stage j).Carrier) :
    (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.stageRegularizedLagrangian j T α = (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.stageRegularizedLagrangian j T α := by
  funext v
  simp only [EventData.ObservedHistory.stageRegularizedLagrangian]
  have he := stageMetric_closedPrefixes_eq H G hinit ht (ht.trans_le htu) (htu.trans_lt hus) hus j (T - v ^ 2)
  convert congrArg (fun g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage j).Carrier =>
    (1 / 2 : ℝ) * g.inner (α v) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α v) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity α v) +
      2 * v ^ 2 * metricScalarAt g (α v)) he using 1 <;> rfl

private theorem incoming_prefix_stageRegularizedAction_eq (j : Fin (H.eventCount + 1))
    (T : ℝ) (α : ℝ → (H.stage j).Carrier) (a b : ℝ) :
    (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.stageRegularizedAction j T α a b = (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.stageRegularizedAction j T α a b := by
  simp only [EventData.ObservedHistory.stageRegularizedAction, incoming_prefix_stageRegularizedLagrangian_eq H G hinit ht htu hus]

private theorem incoming_prefix_stageRegularizedExtendedAction_eq (j : Fin (H.eventCount + 1))
    (T B : ℝ) (α : ℝ → (H.stage j).Carrier) (a b : ℝ) :
    (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.stageRegularizedExtendedAction j T B α a b = (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.stageRegularizedExtendedAction j T B α a b := by
  simp only [EventData.ObservedHistory.stageRegularizedExtendedAction, incoming_prefix_stageRegularizedLagrangian_eq H G hinit ht htu hus]

private theorem incoming_prefix_regularizedStageEnd_eq (T b : ℝ) (j : Fin (H.eventCount + 1)) :
    (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedStageEnd T b j = (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedStageEnd T b j := rfl

private theorem incoming_prefix_integrability_eq (j : Fin (H.eventCount + 1))
    (T a b : ℝ) (hclock : T - a ^ 2 ≤ t) (α : ℝ → (H.stage j).Carrier) :
    IntervalIntegrable ((H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.stageRegularizedLagrangian j T α) volume
      ((H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedStageStart T a j) ((H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedStageEnd T b j) ↔
    IntervalIntegrable ((H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.stageRegularizedLagrangian j T α) volume
      ((H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedStageStart T a j) ((H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedStageEnd T b j) := by
  exact ((congrArg (fun L => IntervalIntegrable L volume _ _)
    (incoming_prefix_stageRegularizedLagrangian_eq H G hinit ht htu hus j T α)).trans
    (congrArg₂ (fun x y => IntervalIntegrable _ volume x y)
      (incoming_prefix_regularizedStageStart_eq H G hinit ht htu hus T a hclock j)
      (incoming_prefix_regularizedStageEnd_eq H G hinit ht htu hus T b j))).to_iff

private theorem incoming_prefix_absolutelyContinuous_eq (j : Fin (H.eventCount + 1))
    (T a b : ℝ) (hclock : T - a ^ 2 ≤ t) (α : ℝ → (H.stage j).Carrier) :
    Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel α
      ((H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedStageStart T a j) ((H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedStageEnd T b j) ↔
    Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel α
      ((H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedStageStart T a j) ((H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedStageEnd T b j) := by
  exact (congrArg₂ (fun x y => Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel α x y)
    (incoming_prefix_regularizedStageStart_eq H G hinit ht htu hus T a hclock j)
    (incoming_prefix_regularizedStageEnd_eq H G hinit ht htu hus T b j)).to_iff

private theorem incoming_prefix_sum_action_eq
    (first last : Fin (H.eventCount + 1)) (T a b : ℝ) (hclock : T - a ^ 2 ≤ t)
    (α : (j : H.toHistory.StageInterval first last) → ℝ → (H.stage j.val).Carrier) :
    (∑ j : H.toHistory.StageInterval first last, (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.stageRegularizedAction j.val T (α j)
      ((H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedStageStart T a j.val) ((H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedStageEnd T b j.val)) =
    ∑ j : H.toHistory.StageInterval first last, (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.stageRegularizedAction j.val T (α j)
      ((H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedStageStart T a j.val) ((H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedStageEnd T b j.val) := by
  apply Finset.sum_congr rfl
  intro j _
  exact (incoming_prefix_stageRegularizedAction_eq H G hinit ht htu hus j.val T (α j) _ _).trans
    (congrArg₂ ((H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.stageRegularizedAction j.val T (α j))
      (incoming_prefix_regularizedStageStart_eq H G hinit ht htu hus T a hclock j.val)
      (incoming_prefix_regularizedStageEnd_eq H G hinit ht htu hus T b j.val))

private theorem incoming_prefix_regularizedExtendedAction_eq
    (first last : Fin (H.eventCount + 1)) (T B a b : ℝ) (hclock : T - a ^ 2 ≤ t)
    (α : (j : H.toHistory.StageInterval first last) → ℝ → (H.stage j.val).Carrier) :
    (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedExtendedAction first last T B a b α =
      (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedExtendedAction first last T B a b α := by
  apply Finset.sum_congr rfl
  intro j _
  exact (incoming_prefix_stageRegularizedExtendedAction_eq H G hinit ht htu hus j.val T B (α j) _ _).trans
    (congrArg₂ ((H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.stageRegularizedExtendedAction j.val T B (α j))
      (incoming_prefix_regularizedStageStart_eq H G hinit ht htu hus T a hclock j.val)
      (incoming_prefix_regularizedStageEnd_eq H G hinit ht htu hus T b j.val))

theorem regularizedC1ActionValues_closedPrefixes_eq
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T a b : ℝ} (hclock : T - a ^ 2 ≤ t)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) :
    (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedC1ActionValues first last hle T a b p q =
      (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedC1ActionValues first last hle T a b p q := by
  ext value
  constructor
  · rintro ⟨ha', hab', hupper, hlower, α, hα, hint, hstart, hend, hnode, hsum⟩
    have hlow : T - b ^ 2 ≤ t := (sub_le_sub_left (pow_le_pow_left₀ ha' hab' 2) T).trans hclock
    refine ⟨ha', hab', (incoming_prefix_stage_upper_eq H G hinit ht htu hus last hclock).mp hupper,
      (incoming_prefix_stageDomain_eq H G hinit ht htu hus first hlow).mp hlower,
      α, hα, ?_, hstart, hend, hnode, ?_⟩
    · intro j
      exact (incoming_prefix_integrability_eq H G hinit ht htu hus j.val T a b hclock (α j)).mp (hint j)
    · exact (incoming_prefix_sum_action_eq H G hinit ht htu hus first last T a b hclock α).symm.trans hsum
  · rintro ⟨ha', hab', hupper, hlower, α, hα, hint, hstart, hend, hnode, hsum⟩
    have hlow : T - b ^ 2 ≤ t := (sub_le_sub_left (pow_le_pow_left₀ ha' hab' 2) T).trans hclock
    refine ⟨ha', hab', (incoming_prefix_stage_upper_eq H G hinit ht htu hus last hclock).mpr hupper,
      (incoming_prefix_stageDomain_eq H G hinit ht htu hus first hlow).mpr hlower,
      α, hα, ?_, hstart, hend, hnode, ?_⟩
    · intro j
      exact (incoming_prefix_integrability_eq H G hinit ht htu hus j.val T a b hclock (α j)).mpr (hint j)
    · exact (incoming_prefix_sum_action_eq H G hinit ht htu hus first last T a b hclock α).trans hsum

theorem regularizedActionValues_closedPrefixes_eq
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B a b : ℝ} (hclock : T - a ^ 2 ≤ t)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) :
    (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedActionValues first last hle T B a b p q =
      (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedActionValues first last hle T B a b p q := by
  ext value
  constructor
  · rintro ⟨ha', hab', hupper, hlower, α, hα, hstart, hend, hnode, hsum⟩
    have hlow : T - b ^ 2 ≤ t := (sub_le_sub_left (pow_le_pow_left₀ ha' hab' 2) T).trans hclock
    refine ⟨ha', hab', (incoming_prefix_stage_upper_eq H G hinit ht htu hus last hclock).mp hupper,
      (incoming_prefix_stageDomain_eq H G hinit ht htu hus first hlow).mp hlower,
      α, ?_, hstart, hend, hnode, ?_⟩
    · intro j
      exact (incoming_prefix_absolutelyContinuous_eq H G hinit ht htu hus j.val T a b hclock (α j)).mp (hα j)
    · exact (incoming_prefix_regularizedExtendedAction_eq H G hinit ht htu hus first last T B a b hclock α).symm.trans hsum
  · rintro ⟨ha', hab', hupper, hlower, α, hα, hstart, hend, hnode, hsum⟩
    have hlow : T - b ^ 2 ≤ t := (sub_le_sub_left (pow_le_pow_left₀ ha' hab' 2) T).trans hclock
    refine ⟨ha', hab', (incoming_prefix_stage_upper_eq H G hinit ht htu hus last hclock).mpr hupper,
      (incoming_prefix_stageDomain_eq H G hinit ht htu hus first hlow).mpr hlower,
      α, ?_, hstart, hend, hnode, ?_⟩
    · intro j
      exact (incoming_prefix_absolutelyContinuous_eq H G hinit ht htu hus j.val T a b hclock (α j)).mpr (hα j)
    · exact (incoming_prefix_regularizedExtendedAction_eq H G hinit ht htu hus first last T B a b hclock α).trans hsum

theorem regularizedC1Cost_closedPrefixes_eq
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T a b : ℝ} (hclock : T - a ^ 2 ≤ t)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) :
    (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedC1Cost first last hle T a b p q =
      (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedC1Cost first last hle T a b p q := by
  exact congrArg (fun V : Set ℝ => sInf ((fun x : ℝ => (x : WithTop ℝ)) '' V))
    (regularizedC1ActionValues_closedPrefixes_eq H G hinit ht htu hus first last hle hclock p q)

theorem regularizedCost_closedPrefixes_eq
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B a b : ℝ} (hclock : T - a ^ 2 ≤ t)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) :
    (H.extendHorizon t ht.le (G.closedPrefix t (H.time_le_horizon.trans_lt ht) (htu.trans_lt hus)) hinit).toHistory.regularizedCost first last hle T B a b p q =
      (H.extendHorizon u (ht.trans_le htu).le (G.closedPrefix u (H.time_le_horizon.trans_lt (ht.trans_le htu)) hus) hinit).toHistory.regularizedCost first last hle T B a b p q := by
  exact congrArg sInf
    (regularizedActionValues_closedPrefixes_eq H G hinit ht htu hus first last hle hclock p q)

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end
