module

public import Mathlib.Topology.Homotopy.Equiv
public import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnectedComponents
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.StandardNeckCutCapInstance
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapPresentation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.StandardNeckCutCap

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem sphereThreeStage_componentCarrier_simplyConnected
    (c : ConnectedComponents sphereThreeStage.Carrier) :
    SimplyConnectedSpace (sphereThreeStage.component c).Carrier := by
  have hconn : ConnectedSpace (Sphere 3) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := EuclideanSpace ℝ (Fin 4))
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  exact @DifferentialGeometry.Topology.simplyConnectedSpace_componentCarrier_of_connected sphereThreeStage.Carrier _
    hconn (inferInstance : SimplyConnectedSpace
      DifferentialGeometry.Topology.SphereThree) c

theorem exists_child_simplyConnected_witness (h : StandardNeckCutCapInputs) :
    ∃ E : SmoothCutCapTransition sphereThreeStage sphereThreeStage sphereThreeStage
        (sphereThreeStage.sum sphereThreeStage),
      (∀ c : ConnectedComponents sphereThreeStage.Carrier,
        SimplyConnectedSpace (sphereThreeStage.component (E.childParent c)).Carrier) ∧
      (∀ c : ConnectedComponents sphereThreeStage.Carrier,
        SimplyConnectedSpace (sphereThreeStage.component c).Carrier) := by
  obtain ⟨E⟩ := nonempty_smoothCutCapTransition_of_standardNeckInputs h
  exact ⟨E, fun c => sphereThreeStage_componentCarrier_simplyConnected _,
    fun c => sphereThreeStage_componentCarrier_simplyConnected _⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
