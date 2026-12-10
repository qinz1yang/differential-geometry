module

public import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus
public import DifferentialGeometry.Topology.VanKampen.ConnectedSumNeckHomotopy
public import DifferentialGeometry.Topology.VanKampen.FreeFactors.StarCoverGroups
public import DifferentialGeometry.Topology.Connected.LocallyPathConnected
public import DifferentialGeometry.Topology.VanKampen.FreeFactors.FiniteCollarFreeFactors
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreComponentRetraction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreNeighborhood
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildSimplicityFrontierReduction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.StaticCapChildGeometry
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemDeformationRetract

public section

section ChildCapGroupsMerge

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.EventData
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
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
    VanKampen.pathConnectedSpace_of_homotopyEquiv H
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

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end
end ChildCapGroupsMerge

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.EventData
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
universe u

end DifferentialGeometry.Topology.ThreeManifold.Surgery
