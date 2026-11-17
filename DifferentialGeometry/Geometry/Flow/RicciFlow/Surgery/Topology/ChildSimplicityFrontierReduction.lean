module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RfsTopologyFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CellAttachmentKernel
public import DifferentialGeometry.Topology.VanKampen.DisjointSimplyConnectedCover

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

theorem pathConnectedSpace_componentCarrier_of_locallyPathConnected {Y : Type u}
    [TopologicalSpace Y] [LocallyPathConnectedSpace Y] (c : ConnectedComponents Y) :
    PathConnectedSpace (ComponentCarrier c) := by
  obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe c
  have hset : ({y : Y | ConnectedComponents.mk y = ConnectedComponents.mk x₀} : Set Y) =
      connectedComponent x₀ := by
    ext y
    exact ConnectedComponents.coe_eq_coe'
  change PathConnectedSpace ↥({y : Y | ConnectedComponents.mk y = ConnectedComponents.mk x₀})
  rw [hset, ← pathComponent_eq_connectedComponent x₀]
  exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponent (x := x₀))

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem pathConnectedSpace_childCore (c : ConnectedComponents Q.Carrier) :
    PathConnectedSpace (E.ChildCore c) := by
  let _ : LocallyPathConnectedSpace (EuclideanHalfSpace 3) :=
    (EuclideanHalfSpace.convex (n := 3)).locallyPathConnectedSpace
  let _ : ChartedSpace (EuclideanHalfSpace 3) ↥E.trace.tubes.core := E.coreCharts
  let _ : LocallyPathConnectedSpace ↥E.trace.tubes.core :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) ↥E.trace.tubes.core
  exact pathConnectedSpace_componentCarrier_of_locallyPathConnected (E.childCoreComponent c)

open DifferentialGeometry.Topology.VanKampen in
theorem childCore_simplyConnected_of_childCarrierSimplyConnected
    (c : ConnectedComponents Q.Carrier) (d : E.ChildCarrierCollaredStarCover c)
    (h : SimplyConnectedSpace (E.ChildCarrier c)) :
    SimplyConnectedSpace (E.ChildCore c) := by
  let _ : PathConnectedSpace (E.ChildCore c) := E.pathConnectedSpace_childCore c
  let _ : PathConnectedSpace Topology.Manifold.ThreeBall := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : ThreeSpace) 1).isPathConnected ⟨0, by simp⟩)
  let e := homotopyEquivOfRetraction (E.childCoreInclusionRestrict c d.core_subset_U) d.retraction
    d.retraction_comp_inclusion d.inclusion_comp_retraction_homotopic
  have hUpc : PathConnectedSpace ↥d.U := Topology.pathConnectedSpace_of_homotopyEquiv e
  have hVpc : ∀ b, PathConnectedSpace ↥(d.V b) := fun b =>
    Topology.pathConnectedSpace_of_homotopyEquiv (Classical.choice (d.ball_homotopy_V b)).symm
  have hcov : SimplyConnectedSpace ↥(d.U ∪ ⋃ b, d.V b) :=
    d.cover.symm ▸
      (Homeomorph.Set.univ (E.ChildCarrier c)).toHomotopyEquiv.simplyConnectedSpace_iff.mpr h
  exact e.simplyConnectedSpace_iff.mpr
    (simplyConnected_coverMembers_of_open_cover_of_pairwise_disjoint_of_fintype d.U d.V
      d.isOpen_U d.isOpen_V d.disjoint_V hUpc hVpc hcov
      (fun b => d.simplyConnectedSpace_inter b)).1

theorem childCore_simplyConnected_iff_childCarrier_of_isEmpty_childCapBoundary
    (c : ConnectedComponents Q.Carrier) [IsEmpty (E.ChildCapBoundary c)] :
    SimplyConnectedSpace (E.ChildCore c) ↔ SimplyConnectedSpace (E.ChildCarrier c) :=
  (E.childCoreHomeomorphOfIsEmptyChildCapBoundary c).toHomotopyEquiv.simplyConnectedSpace_iff

theorem childCoreSimplyConnectedOfParent_of_childCollaredStarCover_of_childCarrier
    (hcover : E.childCollaredStarCoverExists)
    (hchild : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
        SimplyConnectedSpace (E.ChildCarrier c)) :
    E.childCoreSimplyConnectedOfParent :=
  fun c hpar => E.childCore_simplyConnected_of_childCarrierSimplyConnected c
    (hcover c hpar).some (hchild c hpar)

theorem componentwisePuncturedCoreOfParent_of_childCollaredStarCoverExists_and_childCarrierSimplyConnected
    (hcover : E.childCollaredStarCoverExists)
    (hchild : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
        SimplyConnectedSpace (E.ChildCarrier c)) :
    E.ComponentwisePuncturedCoreOfParent :=
  (E.componentwisePuncturedCoreOfParent_iff_childCoreSimplyConnectedOfParent).mpr
    (E.childCoreSimplyConnectedOfParent_of_childCollaredStarCover_of_childCarrier hcover hchild)

theorem childSimplicityFrontier_iff_childCollaredStarCoverExists_and_childCarrierSimplyConnected :
    ChildSimplicityFrontier E ↔
      E.childCollaredStarCoverExists ∧
        ∀ c : ConnectedComponents Q.Carrier,
          SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
            SimplyConnectedSpace (E.ChildCarrier c) :=
  ⟨fun h => ⟨h.1, fun c _ => E.child_simplyConnected_of_childSimplicityFrontier h c⟩,
    fun h => ⟨h.1,
      E.componentwisePuncturedCoreOfParent_of_childCollaredStarCoverExists_and_childCarrierSimplyConnected h.1 h.2⟩⟩

end SmoothCutCapTransition

end DifferentialGeometry.RicciFlow.Surgery.Topology
