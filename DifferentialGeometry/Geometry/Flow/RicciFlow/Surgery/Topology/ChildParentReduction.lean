module

public import Mathlib.Topology.Homotopy.Equiv
public import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnectedComponents
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCarrierCollaredStarCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StandardNeckCutCapInstance

@[expose] public section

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

theorem not_simplyConnectedSpace_childCarrier_of_capRange_eq_univ
    {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)
    (c : ConnectedComponents Q.Carrier) {b₁ b₂ : E.ChildCapBoundary c} (hne : b₁ ≠ b₂)
    (huniv : (⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) = Set.univ) :
    ¬ SimplyConnectedSpace (SmoothCutCapTransition.ChildCarrier c) := by
  intro hsc
  have hiff : SimplyConnectedSpace ↥(univ : Set (SmoothCutCapTransition.ChildCarrier c)) ↔
      SimplyConnectedSpace (SmoothCutCapTransition.ChildCarrier c) :=
    (Homeomorph.Set.univ (SmoothCutCapTransition.ChildCarrier c)).toHomotopyEquiv.simplyConnectedSpace_iff
  exact E.not_simplyConnectedSpace_of_capRange_subset_of_two_caps c hne
    (W := Set.univ) (subset_univ _) (subset_univ _) (by rw [huniv])
    (hiff.mpr hsc)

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
