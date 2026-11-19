module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ControlledExtinctionTimeBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctEventModelConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionFrontierSatisfiability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SmoothCutCapFrameReversing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCurvatureBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem OrientedThreeStage.exists_incomingSlab_terminalLimitMetric_of_metric
    (P : OrientedThreeStage.{u}) (g : P.Metric) (a : ℝ) :
    ∃ s : ℝ, a < s ∧ ∃ G : P.IncomingSlab a s,
      Nonempty G.TerminalLimitMetric ∧ G.flow.base.metric a = g := by
  obtain ⟨b, hab, S, hS⟩ := exists_closedSlab_of_metric P g a
  exact ⟨b, hab, S.restrictIncoming le_rfl S.lt le_rfl,
    ⟨OrientedThreeStage.ClosedSlab.endpointTerminalLimitMetric P S⟩, hS⟩

theorem OrientedThreeStage.exists_retainedCoreEvent_of_isEmpty_output_of_attaching_eq_refl
    {P Q D N : OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N) [IsEmpty Q.Carrier]
    (h : ∀ b, X.attaching b = Diffeomorph.refl (𝓡 2) (Sphere 2) ∞)
    (hout : (SphericalTubeSystem.ofSmoothCutCapTransition X)
      |>.outwardNormalFirstIsStandardSphereOrientation)
    (g : P.Metric) :
    ∃ (s : ℝ) (_ : 0 < s) (E : RetainedCoreEvent P Q 0 s),
      E.incoming.flow.base.metric 0 = g ∧ E.transition.boundaryFrameReversing ∧
        E.toMetricCutCapEvent.hasCutCapCompletion := by
  obtain ⟨s, hs, G, hL, hmet⟩ :=
    OrientedThreeStage.exists_incomingSlab_terminalLimitMetric_of_metric P g 0
  let E : RetainedCoreEvent P Q 0 s :=
    RetainedCoreEvent.ofEmptyOutput X G hL.some (OrientedThreeStage.metricOfIsEmpty Q)
  exact ⟨s, hs, E, hmet, X.boundaryFrameReversing_of_attaching_eq_refl h hout,
    E.toMetricCutCapEvent_hasCutCapCompletion_of_attaching_eq_refl h hout⟩

theorem hasControlledExtinctionWithin_mono
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier} {B B' : ℝ} (hBB' : B ≤ B') :
    HasControlledExtinctionWithin M g B → HasControlledExtinctionWithin M g B' :=
  fun ⟨W, hW⟩ => ⟨W, hW.trans hBB'⟩

theorem exists_hasControlledExtinctionWithin_iff_nonempty
    (M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) :
    (∃ B : ℝ, HasControlledExtinctionWithin M g B) ↔
      Nonempty (PoincareControlledExtinction M g) :=
  ⟨fun ⟨_, h⟩ => nonempty_poincareControlledExtinction_of_hasControlledExtinctionWithin h,
    fun ⟨W⟩ => ⟨W.time, ⟨W, le_rfl⟩⟩⟩

theorem exists_pos_hasControlledExtinctionWithin_of_nonempty
    (M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : Nonempty (PoincareControlledExtinction M g)) :
    ∃ B : ℝ, 0 < B ∧ HasControlledExtinctionWithin M g B :=
  h.elim fun W => ⟨W.time, W.time_pos, ⟨W, le_rfl⟩⟩

theorem hasControlledExtinctionWithin_pos
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier} {B : ℝ}
    (h : HasControlledExtinctionWithin M g B) : 0 < B :=
  lt_of_not_ge fun hB => not_hasControlledExtinctionWithin_of_nonpos hB h

theorem hasControlledExtinctionWithin_of_retainedCoreHistory_time
    {P : OrientedThreeStage.{u}} {g : P.Metric} (H : RetainedCoreHistory.{u})
    [Nonempty P.Carrier]
    (A : InitialIdentification P g H.toHistory)
    (hbfr : ∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing)
    (hctrl : ∀ i : Fin H.eventCount,
      (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) :
    HasControlledExtinctionWithin P.toClosedOrientedManifold g
      (H.time (Fin.last H.eventCount)) :=
  hasControlledExtinctionWithin_of_observedHistory P g H.toHistory A
    (fun i => ((H.coreEvent i).toMetricCutCapEvent_hasCutCapCompletion (hbfr i)).some)
    (fun i => (H.coreEvent i).toMetricCutCapEvent_coreInclusionIsSmoothEmbedding)
    hctrl hempty le_rfl

namespace RetainedCoreEvent

theorem extinctionHistory_time_last {P Q : OrientedThreeStage.{u}} {s : ℝ} (hs : 0 < s)
    (E : RetainedCoreEvent P Q 0 s) :
    (extinctionHistory hs E).time (Fin.last (extinctionHistory hs E).eventCount) = s := rfl

private def extinctionHistory_initial {P Q : OrientedThreeStage.{u}} {g : P.Metric}
    {s : ℝ} (hs : 0 < s) (E : RetainedCoreEvent P Q 0 s)
    (hm : E.incoming.flow.base.metric 0 = g) :
    InitialIdentification P g (extinctionHistory hs E).toHistory := by
  refine ⟨Diffeomorph.refl ThreeModel P.Carrier ∞,
    Topology.ThreeManifold.preservesTangentOrientation_refl P.orientation, ?_⟩
  intro x v w
  change (E.incoming.flow.base.metric 0).inner x
    (mfderiv ThreeModel ThreeModel (id : P.Carrier → P.Carrier) x v)
    (mfderiv ThreeModel ThreeModel (id : P.Carrier → P.Carrier) x w) = g.inner x v w
  rw [mfderiv_id, hm]
  rfl

theorem hasControlledExtinctionWithin_of_extinctionEvent
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    {Q : OrientedThreeStage.{u}} {s : ℝ} (hs : 0 < s) (hQ : IsEmpty Q.Carrier)
    (E : RetainedCoreEvent
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) Q 0 s)
    (hm : E.incoming.flow.base.metric 0 = g)
    (hbfr : E.transition.boundaryFrameReversing)
    (hctrl : E.toMetricCutCapEvent.poincareStandardDiscarded)
    {B : ℝ} (hB : s ≤ B) :
    HasControlledExtinctionWithin M.toClosedOrientedManifold g B := by
  refine hasControlledExtinctionWithin_mono (B := s) (B' := B) hB ?_
  refine @hasControlledExtinctionWithin_of_retainedCoreHistory_time
    (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g
    (extinctionHistory hs E) M.connected.toNonempty (extinctionHistory_initial hs E hm)
    (fun i => ?_) (fun i => ?_) ?_
  · fin_cases i
    exact hbfr
  · fin_cases i
    exact hctrl
  · rw [extinctionHistory_stage_last hs E]
    exact hQ

end RetainedCoreEvent

theorem OrientedThreeStage.ClosedSlab.not_singularEndpoint {P : OrientedThreeStage.{u}}
    {u v : ℝ} (G : P.ClosedSlab u v) :
    ¬ (G.restrictIncoming le_rfl G.lt le_rfl).SingularEndpoint :=
  fun h => OrientedThreeStage.IncomingSlab.terminalRegularRegion_ne_univ_of_singularEndpoint _
    h (G.terminalRegularRegion_eq_univ P)

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
