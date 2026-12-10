module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.PositiveComponentSpaceForm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionCutCapEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffGeometryReduction.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreMetricEvent
public import Mathlib.Topology.Homeomorph.Lemmas
public import DifferentialGeometry.Topology.Connected.Sum
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscarded
public import DifferentialGeometry.Topology.ThreeManifold.CutCapReconstruction

public section

noncomputable section
open Set
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem isEmpty_output_of_preconnected_of_isEmpty_index
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : MetricCutCapEvent P Q a s) [PreconnectedSpace P.Carrier]
    [hIndex : IsEmpty E.transition.trace.tubes.Index] : IsEmpty Q.Carrier := by
  have hboundary : E.transition.boundaryFrameReversing := by
    intro b
    exact (hIndex.false b.1).elim
  let X := DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition
    (E.transition.toSmoothCutCapCompletion hboundary)
  let hX : IsEmpty X.tubes.Index := inferInstanceAs (IsEmpty E.transition.trace.tubes.Index)
  exact @DifferentialGeometry.Topology.SphericalCutCapTransition.isEmpty_output_of_preconnected_of_isEmpty_index
    _ _ X hX (inferInstanceAs (PreconnectedSpace P.Carrier))

theorem exists_poincare_controlled_extinction_of_isEmpty_index_of_positive_or_round_components
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : MetricCutCapEvent P Q 0 s) [PreconnectedSpace P.Carrier]
    [hIndex : IsEmpty E.transition.trace.tubes.Index]
    (hmodels : ∀ C : ConnectedComponents E.discarded.Carrier,
      Nonempty (Geometry.Neck.PositiveComponent
        (M := (E.discarded.toClosedOrientedManifold.component C).Carrier) Set.univ) ∨
      ∃ (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (M := (E.discarded.toClosedOrientedManifold.component C).Carrier))
        (ε : ℝ) (x : (E.discarded.toClosedOrientedManifold.component C).Carrier) (t : ℝ),
        Nonempty (RoundComponent S ε x t Set.univ)) :
    Nonempty (Surgery.PoincareControlledExtinction P.toClosedOrientedManifold
      (E.incoming.flow.metric 0)) := by
  have hboundary : E.transition.boundaryFrameReversing := by
    intro b
    exact (hIndex.false b.1).elim
  have hOld := E.old_eq_retained_of_isEmpty_index
  have hcontrol := E.poincareStandardDiscarded_of_componentwisePositiveOrRoundComponent hmodels
  have hQ := E.isEmpty_output_of_preconnected_of_isEmpty_index
  obtain ⟨H, A, _, hbfr, hctrl, hempty⟩ :=
    (E.toRetainedCoreEvent hOld).exists_extinctHistory E.incoming.lt hQ rfl hboundary hcontrol
  let _ : Nonempty P.Carrier := E.transition.source_nonempty
  exact Surgery.Topology.exists_poincare_controlled_extinction_of_observedHistory P
    (E.incoming.flow.metric 0) H.toHistory A
    (fun i => ((H.coreEvent i).toMetricCutCapEvent_hasCutCapCompletion (hbfr i)).some)
    (fun i => (H.coreEvent i).toMetricCutCapEvent_coreInclusionIsSmoothEmbedding)
    hctrl hempty

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
