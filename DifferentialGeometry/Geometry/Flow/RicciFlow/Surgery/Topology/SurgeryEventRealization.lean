module

public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteHistory.Defs
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandard
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.toSurgery {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) :
    DifferentialGeometry.RicciFlow.Surgery.IncomingSlab
      P.toClosedOrientedManifold a s where
  lt := G.lt
  flow := G.flow
  equation := G.equation
  smoothUpTo := G.smoothUpTo

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.toSurgery
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    {G : P.IncomingSlab a s} (L : G.TerminalLimitMetric) :
    (G.toSurgery).TerminalLimitMetric where
  metric := L.metric
  converges := L.converges

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.toSurgery_lt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) : (G.toSurgery).lt = G.lt := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.toSurgery_flow {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) : (G.toSurgery).flow = G.flow := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.toSurgery_equation {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {a s : ℝ} (G : P.IncomingSlab a s) : (G.toSurgery).equation = G.equation := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.toSurgery_metric
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) : (L.toSurgery).metric = L.metric := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.toSurgery_terminalRegularRegion
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) :
    (G.toSurgery).terminalRegularRegion = G.terminalRegularRegion := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.toSurgery_terminalRegularOpen
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) :
    (G.toSurgery).terminalRegularOpen = G.terminalRegularOpen := rfl

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.toSurgeryFiniteSurgeryHistory (H : EventData.ObservedHistory.{u})
    (hn : 0 < H.eventCount)
    (hev : (i : Fin H.eventCount) →
      DifferentialGeometry.RicciFlow.Surgery.MetricCutCapEvent
        (H.stage i.castSucc).toClosedOrientedManifold
        (H.stage i.succ).toClosedOrientedManifold
        (H.time i.castSucc) (H.time i.succ))
    (hev_initial : ∀ i : Fin H.eventCount,
      (hev i).incoming.flow.metric (H.time i.castSucc) = H.initialMetric i.castSucc)
    (hev_output : ∀ i : Fin H.eventCount,
      (hev i).outputMetric = H.initialMetric i.succ) :
    DifferentialGeometry.RicciFlow.Surgery.FiniteSurgeryHistory.{u} where
  eventCount := H.eventCount
  eventCount_pos := hn
  time := H.time
  time_strictMono := H.time_strictMono
  time_zero := H.time_zero
  stage := fun i => (H.stage i).toClosedOrientedManifold
  initialMetric := fun i => H.initialMetric i
  event := hev
  event_initial := hev_initial
  event_output := hev_output

def sumInlRange (Q D : Type*) [TopologicalSpace Q] [TopologicalSpace D] :
    TopologicalSpace.Opens (Q ⊕ D) :=
  ⟨range (Sum.inl : Q → Q ⊕ D), Topology.IsOpenEmbedding.inl.isOpen_range⟩

def sumInlCorestrict {Q D : Type*} [TopologicalSpace Q] [TopologicalSpace D]
    (q : Q) : sumInlRange Q D :=
  ⟨Sum.inl q, ⟨q, rfl⟩⟩

theorem sumInlCorestrict_val {Q D : Type*} [TopologicalSpace Q] [TopologicalSpace D]
    (q : Q) : ((sumInlCorestrict (D := D) q : sumInlRange Q D) : Q ⊕ D) = Sum.inl q := rfl

noncomputable def sumInlRangeInv {Q D : Type*} [TopologicalSpace Q] [TopologicalSpace D]
    (u : sumInlRange Q D) : Q := Classical.choose u.2

theorem sumInlRangeInv_corestrict {Q D : Type*} [TopologicalSpace Q] [TopologicalSpace D]
    (q : Q) : sumInlRangeInv (sumInlCorestrict (D := D) q) = q := by
  apply Sum.inl_injective (α := Q) (β := D)
  exact Set.apply_rangeSplitting (Sum.inl : Q → Q ⊕ D) (sumInlCorestrict (D := D) q)

theorem sumInlCorestrict_rangeInv {Q D : Type*} [TopologicalSpace Q] [TopologicalSpace D]
    (u : sumInlRange Q D) : sumInlCorestrict (D := D) (sumInlRangeInv u) = u := by
  apply Subtype.ext
  exact Set.apply_rangeSplitting (Sum.inl : Q → Q ⊕ D) u

theorem continuous_sumInlRangeInv {Q D : Type*} [TopologicalSpace Q] [TopologicalSpace D] :
    Continuous (sumInlRangeInv (Q := Q) (D := D)) := by
  refine (Topology.IsEmbedding.inl (X := Q) (Y := D)).continuous_iff.mpr ?_
  have h : (Sum.inl ∘ sumInlRangeInv (Q := Q) (D := D)) =
      (Subtype.val : sumInlRange Q D → Q ⊕ D) :=
    funext fun u => Set.apply_rangeSplitting (Sum.inl : Q → Q ⊕ D) u
  rw [h]
  exact continuous_subtype_val

theorem contMDiff_sumInlRangeInv {Q D : Type*} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [IsManifold (𝓡 3) ∞ Q]
    [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) D] [IsManifold (𝓡 3) ∞ D] :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (sumInlRangeInv (Q := Q) (D := D)) := by
  intro u
  have hφ : IsImmersionAt (𝓡 3) (𝓡 3) ∞ (Sum.inl : Q → Q ⊕ D) (sumInlRangeInv u) :=
    IsImmersion.isImmersionAt
      (IsImmersionOfComplement.sumInl (I := 𝓡 3) (M := Q) (M' := D)).isImmersion _
  rw [ContMDiffAt.iff_comp_isImmersionAt hφ]
  refine ⟨continuous_sumInlRangeInv.continuousAt, ?_⟩
  have h : (Sum.inl ∘ sumInlRangeInv (Q := Q) (D := D)) =
      (Subtype.val : sumInlRange Q D → Q ⊕ D) :=
    funext fun u => Set.apply_rangeSplitting (Sum.inl : Q → Q ⊕ D) u
  rw [h]
  exact contMDiff_subtype_val.contMDiffAt

theorem continuous_sumInlCorestrict {Q D : Type*} [TopologicalSpace Q] [TopologicalSpace D] :
    Continuous (sumInlCorestrict (Q := Q) (D := D)) := by
  refine Topology.IsEmbedding.subtypeVal.continuous_iff.mpr ?_
  have h : (Subtype.val ∘ sumInlCorestrict (Q := Q) (D := D)) = (Sum.inl : Q → Q ⊕ D) :=
    funext fun q => sumInlCorestrict_val q
  rw [h]
  exact continuous_inl

theorem contMDiff_sumInlCorestrict {Q D : Type*} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [IsManifold (𝓡 3) ∞ Q]
    [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) D] [IsManifold (𝓡 3) ∞ D] :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (sumInlCorestrict (Q := Q) (D := D)) := by
  intro q
  have hφ : IsImmersionAt (𝓡 3) (𝓡 3) ∞
      (Subtype.val : sumInlRange Q D → Q ⊕ D) (sumInlCorestrict q) :=
    IsImmersion.isImmersionAt (IsImmersion.of_opens (sumInlRange Q D)) _
  rw [ContMDiffAt.iff_comp_isImmersionAt hφ]
  refine ⟨continuous_sumInlCorestrict.continuousAt, ?_⟩
  have h : (Subtype.val ∘ sumInlCorestrict (Q := Q) (D := D)) = (Sum.inl : Q → Q ⊕ D) :=
    funext fun q => sumInlCorestrict_val q
  rw [h]
  exact (IsSmoothEmbedding.sumInl (I := 𝓡 3) (M := Q) (M' := D)).contMDiff.contMDiffAt

noncomputable def sumInlRangeDiffeomorph {Q D : Type*} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [IsManifold (𝓡 3) ∞ Q]
    [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) D] [IsManifold (𝓡 3) ∞ D] :
    Diffeomorph (𝓡 3) (𝓡 3) (sumInlRange Q D) Q ∞ where
  toEquiv :=
    { toFun := sumInlRangeInv
      invFun := sumInlCorestrict
      left_inv := fun u => sumInlCorestrict_rangeInv u
      right_inv := fun q => sumInlRangeInv_corestrict q }
  contMDiff_toFun := contMDiff_sumInlRangeInv
  contMDiff_invFun := contMDiff_sumInlCorestrict

theorem isSmoothEmbedding_of_comp_sumInl {M Q D : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [IsManifold (𝓡 3) ∞ Q] [TopologicalSpace D]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) D] [IsManifold (𝓡 3) ∞ D]
    (f : M → Q) (h : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ ((Sum.inl : Q → Q ⊕ D) ∘ f)) :
    IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f := by
  let f' : M → sumInlRange Q D := fun x => sumInlCorestrict (Q := Q) (D := D) (f x)
  have hval : (Subtype.val ∘ f') = ((Sum.inl : Q → Q ⊕ D) ∘ f) := rfl
  have hf' : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f' :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
      (𝓡∂ 3) (𝓡 3) (sumInlRange Q D) f' (by rw [hval]; exact h)
  have hout := hf'.diffeomorph_comp (sumInlRangeDiffeomorph (Q := Q) (D := D))
  convert hout using 1
  funext x
  exact (sumInlRangeInv_corestrict (Q := Q) (D := D) (f x)).symm

namespace MetricCutCapEvent

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.surgeryPresentation_coreInclusion (E : EventData.MetricCutCapEvent P Q a s)
    (hc : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion E.transition) (x : E.old) :
    (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition hc).presentation
        ((DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition hc).capping.coreInclusion
          x.1) =
      Sum.inl (E.oldOutput x) := by
  rw [DifferentialGeometry.Topology.ThreeManifold.Surgery.ofSmoothCutCapTransition_presentation,
    DifferentialGeometry.Topology.ThreeManifold.Surgery.ofSmoothCutCapTransition_coreInclusion,
    E.transition.presentation_eq, E.oldOutput_eq]
  rfl

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.surgeryRetainedCore (E : EventData.MetricCutCapEvent P Q a s) (hc : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion E.transition) :
    E.old ⊆ (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition hc).retainedCore :=
  fun _ hx =>
    (DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore_iff E.transition hc _).mpr (E.old_retained hx)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.surgeryContainsOutside (E : EventData.MetricCutCapEvent P Q a s) (hc : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion E.transition)
    (x : (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition hc).tubes.core)
    (hx : x ∈
      (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition hc).retainedCore)
    (hnot : x.1 ∉
      (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition hc).tubes.surgeryRegion) :
    x ∈ (E.old : Set ↑(DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition
      hc).tubes.core) :=
  E.old_contains_outside x
    ((DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore_iff E.transition hc x).mp hx)
    (fun i hi => hnot (Set.mem_iUnion.mpr ⟨i, hi⟩))

noncomputable def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.toSurgery (E : EventData.MetricCutCapEvent P Q a s)
    (hc : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion E.transition)
    (hout : letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : E.old => E.transition.trace.capping.coreInclusion x.1)) :
    DifferentialGeometry.RicciFlow.Surgery.MetricCutCapEvent
      P.toClosedOrientedManifold Q.toClosedOrientedManifold a s := by
  letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  letI : IsManifold (𝓡∂ 3) ∞ E.old := E.oldSmooth
  exact
  { transition := DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition hc
    incoming := E.incoming.toSurgery
    terminal := E.terminal.toSurgery
    outputMetric := E.outputMetric
    unchanged := E.old
    unchanged_compact := E.old_compact
    unchanged_retained := EventData.MetricCutCapEvent.surgeryRetainedCore E hc
    unchangedCharts := E.oldCharts
    unchangedSmooth := E.oldSmooth
    unchanged_induced := E.old_induced
    terminalInclusion := E.oldTerminal
    terminalInclusion_eq := E.oldTerminal_eq
    terminalInclusion_smooth := by
      refine DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        _ E.oldTerminal ?_
      convert E.old_induced using 1
      funext x
      exact E.oldTerminal_eq x
    outputInclusion := E.oldOutput
    outputInclusion_eq := EventData.MetricCutCapEvent.surgeryPresentation_coreInclusion E hc
    outputInclusion_smooth := by
      have hG : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
          (fun x : E.old =>
            E.transition.presentation (E.transition.trace.capping.coreInclusion x.1)) :=
        hout.diffeomorph_comp E.transition.presentation
      have hG' : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
          ((Sum.inl : Q.Carrier → Q.Carrier ⊕ E.discarded.Carrier) ∘
            (fun x : E.old => E.oldOutput x)) := by
        convert hG using 1
        funext x
        rw [Function.comp_apply, E.transition.presentation_eq, E.oldOutput_eq]
      exact isSmoothEmbedding_of_comp_sumInl (fun x : E.old => E.oldOutput x) hG'
    unchanged_metric_eq := E.old_metric_eq
    unchanged_contains_outside := EventData.MetricCutCapEvent.surgeryContainsOutside E hc
    every_component_meets_unchanged := E.every_child_meets_old }

end MetricCutCapEvent

namespace ObservedHistory

variable (H : EventData.ObservedHistory.{u})

noncomputable def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.toSurgeryEvents
    (hc : (i : Fin H.eventCount) → DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition)
    (hout : (i : Fin H.eventCount) →
      letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : (H.event i).old => (H.event i).transition.trace.capping.coreInclusion x.1)) :
    (i : Fin H.eventCount) →
      DifferentialGeometry.RicciFlow.Surgery.MetricCutCapEvent
        (H.stage i.castSucc).toClosedOrientedManifold
        (H.stage i.succ).toClosedOrientedManifold
        (H.time i.castSucc) (H.time i.succ) :=
  fun i => EventData.MetricCutCapEvent.toSurgery (H.event i) (hc i) (hout i)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.toSurgeryEvents_initial
    (hc : (i : Fin H.eventCount) → DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition)
    (hout : (i : Fin H.eventCount) →
      letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : (H.event i).old => (H.event i).transition.trace.capping.coreInclusion x.1))
    (i : Fin H.eventCount) :
    ((H.toSurgeryEvents hc hout) i).incoming.flow.metric (H.time i.castSucc) =
      H.initialMetric i.castSucc :=
  H.event_initial i

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.toSurgeryEvents_output
    (hc : (i : Fin H.eventCount) → DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition)
    (hout : (i : Fin H.eventCount) →
      letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : (H.event i).old => (H.event i).transition.trace.capping.coreInclusion x.1))
    (i : Fin H.eventCount) :
    ((H.toSurgeryEvents hc hout) i).outputMetric = H.initialMetric i.succ :=
  H.event_output i

noncomputable def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.toSurgeryFiniteSurgeryHistoryOfCutCapCompletion (H : EventData.ObservedHistory.{u})
    (hn : 0 < H.eventCount)
    (hc : (i : Fin H.eventCount) → DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition)
    (hout : (i : Fin H.eventCount) →
      letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : (H.event i).old => (H.event i).transition.trace.capping.coreInclusion x.1)) :
    DifferentialGeometry.RicciFlow.Surgery.FiniteSurgeryHistory.{u} :=
  H.toSurgeryFiniteSurgeryHistory hn (H.toSurgeryEvents hc hout)
    (H.toSurgeryEvents_initial hc hout) (H.toSurgeryEvents_output hc hout)

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
