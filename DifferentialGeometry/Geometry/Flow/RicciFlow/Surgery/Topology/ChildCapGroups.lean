module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCapInterior
public import DifferentialGeometry.Topology.VanKampen.ConnectedSumNeckHomotopy
public import DifferentialGeometry.Topology.VanKampen.FreeFactors.StarCoverGroups
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplicityFrontierReduction

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem child_fundamentalGroup_equiv_core {P Q D N : OrientedThreeStage.{u}}
    (E : SmoothCutCapTransition P Q D N) (c : ConnectedComponents Q.Carrier)
    (x : E.ChildCore c) (y : SmoothCutCapTransition.ChildCarrier c) :
    Nonempty (FundamentalGroup (SmoothCutCapTransition.ChildCarrier c) y ≃* FundamentalGroup (E.ChildCore c) x) := by
  let r : ℝ := 1 / 2
  have hr : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  let H := E.childCoreNeighborhoodHomotopyEquiv c hr hr1
  let : PathConnectedSpace (E.ChildCore c) := SmoothCutCapTransition.pathConnectedSpace_childCore E c
  let : PathConnectedSpace (E.childCoreNeighborhood c r) :=
    ThreeManifold.pathConnectedSpace_of_homotopyEquiv H
  let : ∀ b : E.ChildCapBoundary c, SimplyConnectedSpace (E.childCapInterior c b) :=
    fun b => E.simplyConnectedSpace_childCapInterior c b
  let : ∀ b : E.ChildCapBoundary c,
      SimplyConnectedSpace ↥(E.childCoreNeighborhood c r ∩ E.childCapInterior c b) :=
    fun b => E.simplyConnectedSpace_childCoreNeighborhood_inter_childCapInterior c b hr1
  obtain ⟨e⟩ := DifferentialGeometry.Topology.star_cover_fundamentalGroup_equiv
    (E.childCoreNeighborhood c r) (E.childCapInterior c)
    (E.isOpen_childCoreNeighborhood c r) (E.isOpen_childCapInterior c)
    (E.childCoreNeighborhood_union_iUnion_childCapInterior c hr1)
    (E.pairwise_disjoint_childCapInterior c) (H x) y
  let a := fundamentalGroupMulEquivOfHomotopyEquiv H x (H x) rfl
  exact ⟨e.trans a.symm⟩

theorem child_fundamentalGroup_equiv_puncturedCore {P Q D N : OrientedThreeStage.{u}}
    (E : SmoothCutCapTransition P Q D N) (c : ConnectedComponents Q.Carrier)
    (z : E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c))
    (y : SmoothCutCapTransition.ChildCarrier c) :
    Nonempty (FundamentalGroup (SmoothCutCapTransition.ChildCarrier c) y ≃*
      FundamentalGroup ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) z) := by
  let H := E.trace.tubes.puncturedCoreComponentHomotopyEquivCoreComponent
    E.tube_smooth (E.childCoreComponent c)
  obtain ⟨e⟩ := child_fundamentalGroup_equiv_core E c (H z) y
  let a := fundamentalGroupMulEquivOfHomotopyEquiv H z (H z) rfl
  exact ⟨e.trans a.symm⟩

theorem child_fundamentalGroup_card_eq_puncturedCore {P Q D N : OrientedThreeStage.{u}}
    (E : SmoothCutCapTransition P Q D N) (c : ConnectedComponents Q.Carrier)
    (z : E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c))
    (y : SmoothCutCapTransition.ChildCarrier c) :
    Nat.card (FundamentalGroup (SmoothCutCapTransition.ChildCarrier c) y) =
      Nat.card (FundamentalGroup
        ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) z) := by
  obtain ⟨e⟩ := child_fundamentalGroup_equiv_puncturedCore E c z y
  exact Nat.card_congr e.toEquiv

end DifferentialGeometry.RicciFlow.Surgery
