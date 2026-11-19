module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalRegularRegionTail
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctEventExistence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem nonempty_metricCutCapEvent_of_isEmpty_output
    {P Q D N : OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N) [IsEmpty Q.Carrier]
    (g : P.Metric) (a : ℝ) :
    ∃ b : ℝ, a < b ∧ Nonempty (MetricCutCapEvent P Q a b) := by
  obtain ⟨b, hab, G, hL, -⟩ := _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.exists_incomingSlab_terminalLimitMetric_of_metric P g a
  exact ⟨b, hab,
    (MetricCutCapEvent.nonempty_iff_of_isEmpty_output (P := P) (Q := Q) (a := a) (s := b)).mpr
      ⟨D, N, X, G, hL, SmoothCutCapTransition.retainedCore_eq_empty_of_isEmpty X⟩⟩

theorem nonempty_retainedCoreEvent_of_isEmpty_output
    {P Q D N : OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N) [IsEmpty Q.Carrier]
    (g : P.Metric) (a : ℝ) :
    ∃ b : ℝ, a < b ∧ Nonempty (RetainedCoreEvent P Q a b) := by
  obtain ⟨b, hab, G, hL, -⟩ := _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.exists_incomingSlab_terminalLimitMetric_of_metric P g a
  exact ⟨b, hab,
    (RetainedCoreEvent.nonempty_iff_of_isEmpty_output (P := P) (Q := Q) (a := a) (s := b)).mpr
      ⟨D, N, X, G, hL, SmoothCutCapTransition.retainedCore_eq_empty_of_isEmpty X⟩⟩

namespace RetainedCoreEvent

theorem exists_extinctHistory {P Q : OrientedThreeStage.{u}} {g : P.Metric} {s : ℝ} (hs : 0 < s)
    (hQ : IsEmpty Q.Carrier) (E : RetainedCoreEvent P Q 0 s)
    (hm : E.incoming.flow.base.metric 0 = g)
    (hbfr : E.transition.boundaryFrameReversing)
    (hctrl : E.toMetricCutCapEvent.poincareStandardDiscarded) :
    ∃ (H : RetainedCoreHistory.{u}) (_ : InitialIdentification P g H.toHistory),
      H.eventCount = 1 ∧
      (∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin H.eventCount,
        (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  refine ⟨extinctionHistory hs E, ?_, rfl, ?_, ?_, ?_⟩
  · refine ⟨Diffeomorph.refl ThreeModel P.Carrier ∞,
      Topology.ThreeManifold.preservesTangentOrientation_refl P.orientation, ?_⟩
    intro x v w
    change (E.incoming.flow.base.metric 0).inner x
      (mfderiv ThreeModel ThreeModel (id : P.Carrier → P.Carrier) x v)
      (mfderiv ThreeModel ThreeModel (id : P.Carrier → P.Carrier) x w) = g.inner x v w
    rw [mfderiv_id, hm]
    rfl
  · intro i
    fin_cases i
    exact hbfr
  · intro i
    fin_cases i
    exact hctrl
  · rw [extinctionHistory_stage_last]
    exact hQ

end RetainedCoreEvent

namespace RetainedCoreHistory

theorem appendEventCompatible_of_finalSlab_eq_closedPrefix (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hhor : H.horizon < s)
    (hcap : ∀ hh : H.time (Fin.last H.eventCount) < H.horizon,
      H.finalSlab hh = E.incoming.closedPrefix H.horizon hh hhor) :
    H.appendEventCompatible E := by
  intro hh τ _
  rw [hcap hh]
  rfl

theorem nonempty_eventMasterFlow_of_finalSlab_eq_closedPrefix (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hne : H.time (Fin.last H.eventCount) < H.horizon) (hhor : H.horizon < s)
    (hcap : ∀ hh : H.time (Fin.last H.eventCount) < H.horizon,
      H.finalSlab hh = E.incoming.closedPrefix H.horizon hh hhor) :
    Nonempty (H.eventMasterFlow E) :=
  exists_eventMasterFlow_of_appendEventCompatible H E hne
    (H.appendEventCompatible_of_finalSlab_eq_closedPrefix E hhor hcap)

theorem appendEvent_isPrefixOf_of_finalSlab_eq_closedPrefix (H : RetainedCoreHistory.{u})
    {Q : OrientedThreeStage.{u}} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (hhor : H.horizon < s)
    (hcap : ∀ hh : H.time (Fin.last H.eventCount) < H.horizon,
      H.finalSlab hh = E.incoming.closedPrefix H.horizon hh hhor) :
    (H.toHistory).IsPrefixOf (H.appendEvent hs E hinit).toHistory :=
  appendEvent_isPrefixOf H hs E hinit hhor
    (H.appendEventCompatible_of_finalSlab_eq_closedPrefix E hhor hcap)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
