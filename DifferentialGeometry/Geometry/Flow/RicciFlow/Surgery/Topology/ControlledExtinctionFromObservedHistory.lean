module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ControlledExtinction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurgeryEventRealization
public import DifferentialGeometry.Topology.Manifold.CollarFamily
public import DifferentialGeometry.Topology.Manifold.Orientation.LocalClassTransport
import all DifferentialGeometry.Topology.Manifold.Orientation.LocalClassTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Topology (mfderivToContinuousLinearEquiv_toLinearEquiv_eq_ofBijective)
open DifferentialGeometry.Topology (preservesTangentOrientation_of_preservesManifoldOrientation)

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem disjointBoundaryCollarFamily_holds :
    DifferentialGeometry.Topology.Manifold.Reconstruction.disjointBoundaryCollarFamily.{u} := by
  intro X _ _ ι _ S _ _ e c hc h0 hdisj
  exact DifferentialGeometry.Topology.Manifold.CollarFamily.disjointBoundaryCollarFamily hc h0 hdisj

theorem seifertVanKampenPushout_holds :
    DifferentialGeometry.Topology.Manifold.Reconstruction.seifertVanKampenPushout.{u} := by
  intro X _ U V hU hV hcover
  exact DifferentialGeometry.Topology.VanKampen.seifertVanKampen U V hU hV hcover

def _root_.DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.toManifoldOrientation {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) : ManifoldOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel M 3 where
  dimension_eq := by simp
  orientation := o.orientation
  locally_constant := o.locally_constant

nonrec
theorem mfderivToContinuousLinearEquiv_toLinearEquiv_eq_ofBijective
    {M N : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    (f : M ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ N) (x : M)
    (hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x)) :
    (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
      LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x).toLinearMap hf := by
  exact mfderivToContinuousLinearEquiv_toLinearEquiv_eq_ofBijective f x hf

theorem preservesOrientation_of_preservesTangentOrientation
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] (oM : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    {N : Type u} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] (oN : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection N)
    (f : M ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ N)
    (h : DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientation oM oN f) :
    f.preservesOrientation oM.toManifoldOrientation oN.toManifoldOrientation := by
  intro x
  obtain ⟨hf, hfx⟩ := h.2 x
  rw [mfderivToContinuousLinearEquiv_toLinearEquiv_eq_ofBijective f x hf]
  exact hfx

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

nonrec
theorem preservesTangentOrientation_of_preservesManifoldOrientation
    {N : Type u} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N]
    (oM : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (oN : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection N)
    (f : M ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ N)
    (h : f.preservesOrientation oM.toManifoldOrientation oN.toManifoldOrientation) :
    DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientation oM oN f := by
  exact preservesTangentOrientation_of_preservesManifoldOrientation oM oN f h

end

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.preservesOrientation_toClosedOrientedManifold
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {f : P.Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ Q.Carrier}
    (h : DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientation P.orientation Q.orientation f) :
    f.preservesOrientation P.toClosedOrientedManifold.orientation
      Q.toClosedOrientedManifold.orientation := by
  intro x
  exact preservesOrientation_of_preservesTangentOrientation
    P.orientation Q.orientation f h x

def InitialIdentification.toFiniteSurgeryHistory
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {H : EventData.ObservedHistory.{u}}
    (A : InitialIdentification P g H) (hn : 0 < H.eventCount)
    (bridge : (i : Fin H.eventCount) →
      DifferentialGeometry.RicciFlow.Surgery.MetricCutCapEvent
        (H.stage i.castSucc).toClosedOrientedManifold
        (H.stage i.succ).toClosedOrientedManifold
        (H.time i.castSucc) (H.time i.succ))
    (hbridge_initial : ∀ i : Fin H.eventCount,
      (bridge i).incoming.flow.metric (H.time i.castSucc) = H.initialMetric i.castSucc)
    (hbridge_output : ∀ i : Fin H.eventCount,
      (bridge i).outputMetric = H.initialMetric i.succ) :
    (H.toSurgeryFiniteSurgeryHistory hn bridge hbridge_initial hbridge_output).InitialIdentification
      P.toClosedOrientedManifold g where
  diffeomorph := A.map
  orientation_preserving :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.preservesOrientation_toClosedOrientedManifold A.positive
  metric_eq := A.metric_eq

theorem exists_poincare_controlled_extinction_of_observedHistory
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (H : EventData.ObservedHistory.{u})
    (A : InitialIdentification P g H) [Nonempty P.Carrier]
    (hc : (i : Fin H.eventCount) → DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition)
    (hout : (i : Fin H.eventCount) →
      letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (fun x : (H.event i).old => (H.event i).transition.trace.capping.coreInclusion x.1))
    (hctrl : ∀ i : Fin H.eventCount, ∀ c : ConnectedComponents (H.event i).discarded.Carrier,
      DifferentialGeometry.Topology.isPoincareStandard
        ((H.event i).discarded.toClosedOrientedManifold.component c).Carrier)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) :
    Nonempty (PoincareControlledExtinction P.toClosedOrientedManifold g) := by
  have hn : 0 < H.eventCount :=
    @EventData.ObservedHistory.eventCount_pos_of_empty H A.initial_nonempty hempty
  refine ⟨{ history := H.toSurgeryFiniteSurgeryHistoryOfCutCapCompletion hn hc hout
            time := H.time (Fin.last H.eventCount)
            time_pos := H.last_time_pos hn
            initial := A.toFiniteSurgeryHistory hn (H.toSurgeryEvents hc hout)
              (H.toSurgeryEvents_initial hc hout) (H.toSurgeryEvents_output hc hout)
            controlled := ?_
            extinct := ?_ }⟩
  · intro i
    exact DifferentialGeometry.Topology.ThreeManifold.Surgery.ofSmoothCutCapTransition_poincareControlled
      (H.event i).transition (hc i) (hctrl i)
  · exact ⟨rfl, hempty⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
