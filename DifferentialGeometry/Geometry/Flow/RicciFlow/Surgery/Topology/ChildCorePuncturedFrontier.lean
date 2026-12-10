module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCorePuncturedFrontier
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCarrierCoreCapCoverFrontier
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreRetraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CoreTopology
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemCoreRetraction
public import DifferentialGeometry.Topology.Connected.LocallyPathConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem componentwiseSimplyConnected_emptyTubeSystem_of_totallyDisconnected
    (M : Type*) [TopologicalSpace M] [TotallyDisconnectedSpace M] :
    (DifferentialGeometry.Topology.ThreeManifold.Surgery.emptyTubeSystem M).componentwiseSimplyConnected := by
  intro c
  have hne : Nonempty (DifferentialGeometry.Topology.ThreeManifold.ComponentCarrier c) := by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c
    exact ⟨⟨x, hx⟩⟩
  have hsub : Subsingleton (DifferentialGeometry.Topology.ThreeManifold.ComponentCarrier c) :=
    ⟨fun x y => Subtype.ext (by
      have hcomp : x.1 ∈ connectedComponent y.1 :=
        ConnectedComponents.coe_eq_coe'.mp (x.2.trans y.2.symm)
      have hsing : connectedComponent y.1 = {y.1} := connectedComponent_eq_singleton y.1
      rw [hsing] at hcomp
      simpa using hcomp)⟩
  exact SimplyConnectedSpace.ofContractible (DifferentialGeometry.Topology.ThreeManifold.ComponentCarrier c)

theorem exists_tubeSystem_componentwiseSimplyConnected_not_simplyConnectedSpace :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : DifferentialGeometry.Topology.ThreeManifold.TubeSystem M),
      T.componentwiseSimplyConnected ∧ ¬ SimplyConnectedSpace ↥T.puncturedCore := by
  have hI : IsEmpty (DifferentialGeometry.Topology.ThreeManifold.Surgery.emptyTubeSystem Bool).Index := ⟨fun a => a.elim⟩
  refine ⟨Bool, inferInstance, DifferentialGeometry.Topology.ThreeManifold.Surgery.emptyTubeSystem Bool,
    componentwiseSimplyConnected_emptyTubeSystem_of_totallyDisconnected Bool, fun hsc => ?_⟩
  have := (DifferentialGeometry.Topology.ThreeManifold.Surgery.emptyTubeSystem Bool).simplyConnectedSpace_puncturedCore_iff_of_isEmpty.mp hsc
  exact not_pathConnectedSpace_of_totallyDisconnectedSpace_of_nontrivial (X := Bool) inferInstance

namespace SmoothCutCapTransition

variable {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (E : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)

def _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.ComponentwisePuncturedCoreSimpleConnected : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c))

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.componentwisePuncturedCore_of_childCoreSimplyConnected
    (h : ∀ c : ConnectedComponents Q.Carrier, SimplyConnectedSpace (E.ChildCore c)) :
    E.ComponentwisePuncturedCoreSimpleConnected :=
  fun c => (E.trace.tubes.simplyConnectedSpace_puncturedCoreComponent_iff_coreComponent
    (fun a => E.tube_smooth a) (E.childCoreComponent c)).mpr (h c)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.childCoreSimplyConnected_of_componentwisePuncturedCore
    (h : E.ComponentwisePuncturedCoreSimpleConnected) :
    ∀ c : ConnectedComponents Q.Carrier, SimplyConnectedSpace (E.ChildCore c) :=
  fun c => E.simplyConnectedSpace_childCore_of_puncturedCoreComponent c (h c)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.child_simplyConnected_of_frontiers
    (hcover : E.childCoreCapCoverExists)
    (hpc : E.ComponentwisePuncturedCoreSimpleConnected)
    (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (Q.component c).Carrier :=
  E.child_simplyConnected_of_childCarrierCoreCapCover
    (fun c' h' => Classical.choice (hcover c' h')) (fun c' => hpc c') c

end SmoothCutCapTransition

end DifferentialGeometry.RicciFlow.Surgery.Topology
