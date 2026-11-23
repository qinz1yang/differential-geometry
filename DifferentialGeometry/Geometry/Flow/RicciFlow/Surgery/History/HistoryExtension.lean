module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPrefixChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SlabCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerBookkeeping
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Interval.Finset.Nat
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MaximalSlab
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTimeTranslation

@[expose] public section

section FinitePrefixSource

set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem event_index_lt_of_isPrefix
    {H K : ObservedHistory.{u}} (h : H.IsPrefixOf K)
    (j : Fin K.eventCount) (hj : K.time j.succ ≤ H.horizon) :
    j.val < H.eventCount := by
  let a : Icc (0 : ℝ) K.horizon :=
    ⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩
  have hstage : j.succ ≤ K.activeStage a := K.le_activeStage a j.succ hj
  have hc := h.presentation.count_eq
  change (K.activeStage a).val = H.eventCount at hc
  have hval : j.val + 1 ≤ (K.activeStage a).val := by
    simpa only [Fin.val_succ] using Fin.le_def.mp hstage
  omega

theorem exists_prefix_containing_events_before
    {H : ℕ → ObservedHistory.{u}}
    (hmono : ∀ m n, m ≤ n → (H m).IsPrefixOf (H n))
    (hhorizon : ∀ n, (H n).horizon = (n : ℝ))
    (T : ℝ) :
    ∃ N : ℕ, T < (N : ℝ) ∧
      ∀ (n : ℕ) (hNn : N ≤ n) (j : Fin (H n).eventCount),
        (H n).time j.succ ≤ T →
        ∃! i : Fin (H N).eventCount,
          i.castLE (DifferentialGeometry.RicciFlow.Surgery.Topology.eventCount_le_of_isPrefixOf (hmono N n hNn)) = j := by
  obtain ⟨N, hTN⟩ := exists_nat_gt T
  refine ⟨N, hTN, ?_⟩
  intro n hNn j hj
  have hprefix : (H N).IsPrefixOf (H n) := hmono N n hNn
  have hTN' : T < (H N).horizon := by rwa [hhorizon N]
  have hbirth : (H n).time j.succ ≤ (H N).horizon := hj.trans hTN'.le
  have hjlt : j.val < (H N).eventCount :=
    event_index_lt_of_isPrefix hprefix j hbirth
  refine ⟨⟨j.val, hjlt⟩, ?_, ?_⟩
  · apply Fin.ext
    rfl
  · intro i hi
    apply Fin.ext
    simpa using congrArg Fin.val hi

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end FinitePrefixSource

section MarkedContinuationSource

set_option autoImplicit false
noncomputable section
open Set
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem marking_of_prefix {P : OrientedThreeStage.{u}} {g : P.Metric}
    {H K : ObservedHistory.{u}} (A : InitialIdentification P g H)
    (hp : H.IsPrefixOf K) : ∃ A' : InitialIdentification P g K, A.IsPrefixOf A' := by
  have hs : K.stage 0 = H.stage 0 := by
    simpa only [Fin.cast_zero,ObservedHistory.restrict_stage_zero]
      using hp.presentation.stage_eq 0
  have hm : HEq (K.initialMetric 0) (H.initialMetric 0) := by
    simpa only [Fin.cast_zero,ObservedHistory.restrict_initialMetric_zero,
      ObservedHistory.restrict_stage_zero] using hp.presentation.initialMetric_heq 0
  exact ⟨A.ofStageZero hs hm, hp, (A.map_of_stageZero_heq hs hm).symm⟩

theorem marked_singular_event_extension {P Q : OrientedThreeStage.{u}} {g : P.Metric}
    (H : RetainedCoreHistory.{u}) (A : InitialIdentification P g H.toHistory) {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hi : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hs : E.incoming.SingularEndpoint) :
    ∃ A' : InitialIdentification P g (H.appendEvent E.incoming.lt E hi).toHistory,
      A.IsPrefixOf A' :=
  marking_of_prefix A (singular_event_preserves_prefix H E hi hs)

theorem marked_closed_extension {P : OrientedThreeStage.{u}} {g : P.Metric}
    (H : RetainedCoreHistory.{u}) (A : InitialIdentification P g H.toHistory)
    {T : ℝ} (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab
      (H.time (Fin.last H.eventCount)) T)
    (hi : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    ∃ A' : InitialIdentification P g (H.extendHorizon T hT S hi).toHistory,
      A.IsPrefixOf A' :=
  marking_of_prefix A (closed_extension_preserves_prefix H hT S hi)

end DifferentialGeometry.RicciFlow.Surgery
end
end MarkedContinuationSource

section FiniteObservationContinuationSource

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.exists_closedSlab_extension_of_eventCount_bounded
    (H : RetainedCoreHistory.{u}) (S : Set (RetainedCoreHistory.{u}))
    (hH : H ∈ S) {B : ℝ} {N : ℕ}
    (hprefix : ∀ K ∈ S, H.toHistory.IsPrefixOf K.toHistory)
    (hhorizon : ∀ K ∈ S, K.horizon ≤ B)
    (hcount : ∀ K ∈ S, K.eventCount ≤ N)
    (hproduce : ∀ K ∈ S, K.horizon < B →
      ∀ (s : ℝ) (G : (K.stage (Fin.last K.eventCount)).IncomingSlab
        (K.time (Fin.last K.eventCount)) s),
      s ≤ B →
      G.flow.base.metric (K.time (Fin.last K.eventCount)) =
        K.initialMetric (Fin.last K.eventCount) → G.SingularEndpoint →
      ∃ (Q : OrientedThreeStage.{u})
        (E : RetainedCoreEvent (K.stage (Fin.last K.eventCount)) Q
          (K.time (Fin.last K.eventCount)) s)
        (hinit : E.incoming.flow.base.metric (K.time (Fin.last K.eventCount)) =
          K.initialMetric (Fin.last K.eventCount)),
        E.incoming = G ∧ K.appendEvent E.incoming.lt E hinit ∈ S) :
    ∃ J ∈ S, J.horizon = B ∨
      ∃ (hB : J.horizon ≤ B)
        (G : (J.stage (Fin.last J.eventCount)).ClosedSlab
          (J.time (Fin.last J.eventCount)) B)
        (hG : G.flow.base.metric (J.time (Fin.last J.eventCount)) =
          J.initialMetric (Fin.last J.eventCount)),
        H.toHistory.IsPrefixOf (J.extendHorizon B hB G hG).toHistory := by
  classical
  have hfinite : (RetainedCoreHistory.eventCount '' S).Finite := by
    apply (Set.finite_Iic N).subset
    rintro n ⟨K, hK, rfl⟩
    exact hcount K hK
  obtain ⟨n, hn, hmax⟩ := Set.exists_max_image
    (RetainedCoreHistory.eventCount '' S) id hfinite ⟨H.eventCount, H, hH, rfl⟩
  obtain ⟨K, hK, rfl⟩ := hn
  have hmaxK : ∀ L ∈ S, L.eventCount ≤ K.eventCount :=
    fun L hL => hmax _ ⟨L, hL, rfl⟩
  rcases eq_or_lt_of_le (hhorizon K hK) with heq | hlt
  · exact ⟨K, hK, Or.inl heq⟩
  obtain ⟨G, hinit⟩ | ⟨s, G, hs, hinit, hsing⟩ :=
    (K.stage (Fin.last K.eventCount)).exists_closedSlab_or_singular_incomingSlab_from_time
      (K.initialMetric (Fin.last K.eventCount)) (K.time_le_horizon.trans_lt hlt)
  · refine ⟨K, hK, Or.inr ⟨hlt.le, G, hinit, ?_⟩⟩
    exact (hprefix K hK).trans
      (DifferentialGeometry.RicciFlow.Surgery.closed_extension_preserves_prefix K hlt.le G hinit)
  · obtain ⟨Q, E, hE, -, hmem⟩ := hproduce K hK hlt s G hs hinit hsing
    have hbad := hmaxK (K.appendEvent E.incoming.lt E hE) hmem
    change K.eventCount + 1 ≤ K.eventCount at hbad
    omega

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end FiniteObservationContinuationSource

section TerminalTimeTranslationSource

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem translated_terminal_region {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (c : ℝ) :
    (G.timeTranslate c).terminalRegularRegion = G.terminalRegularRegion := by
  ext x
  constructor
  · rintro ⟨U,hU,hx,d,hd,K,hK,hb⟩
    refine ⟨U,hU,hx,d-c,⟨by linarith [hd.1],by linarith [hd.2]⟩,K,hK,?_⟩
    intro y hy t ht
    have h := hb y hy (t+c) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simpa only [OrientedThreeStage.IncomingSlab.timeTranslate_riemannNorm,
      add_sub_cancel_right] using h
  · rintro ⟨U,hU,hx,d,hd,K,hK,hb⟩
    refine ⟨U,hU,hx,d+c,⟨by linarith [hd.1],by linarith [hd.2]⟩,K,hK,?_⟩
    intro y hy t ht
    exact hb y hy (t-c) ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem translated_terminal_open {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (c : ℝ) :
    (G.timeTranslate c).terminalRegularOpen = G.terminalRegularOpen := by
  apply SetLike.coe_injective
  exact translated_terminal_region G c

theorem translated_convergence {P : OrientedThreeStage.{u}}
    (U V : TopologicalSpace.Opens P.Carrier) (hUV : U = V)
    (g : ℝ → P.Metric) (m : SmoothRiemannianMetric ThreeModel U)
    (a s c : ℝ)
    (h : ∀ K : Set U, IsCompact K → ∀ j ε, 0 < ε → ∃ d ∈ Ico a s,
      ∀ t ∈ Ioo d s, ∀ x ∈ K,
        CheegerGromovCompactness.metricDerivNorm j ((g t).restrictOpen U) m m x < ε) :
    ∀ K : Set V, IsCompact K → ∀ j ε, 0 < ε → ∃ d ∈ Ico (a+c) (s+c),
      ∀ t ∈ Ioo d (s+c), ∀ x ∈ K,
        CheegerGromovCompactness.metricDerivNorm j ((g (t-c)).restrictOpen V)
          (hUV ▸ m) (hUV ▸ m) x < ε := by
  cases hUV
  intro K hK j ε hε
  obtain ⟨d,hd,hb⟩ := h K hK j ε hε
  refine ⟨d+c,⟨by linarith [hd.1],by linarith [hd.2]⟩,?_⟩
  intro t ht x hx
  exact hb (t-c) ⟨by linarith [ht.1],by linarith [ht.2]⟩ x hx

def translateTerminalLimitMetric {P : OrientedThreeStage.{u}} {a s : ℝ}
    {G : P.IncomingSlab a s} (L : G.TerminalLimitMetric) (c : ℝ) :
    (G.timeTranslate c).TerminalLimitMetric where
  metric := (translated_terminal_open G c).symm ▸ L.metric
  converges := translated_convergence G.terminalRegularOpen
    (G.timeTranslate c).terminalRegularOpen (translated_terminal_open G c).symm
    G.flow.base.metric L.metric a s c L.converges

end DifferentialGeometry.RicciFlow.Surgery
end
end TerminalTimeTranslationSource

