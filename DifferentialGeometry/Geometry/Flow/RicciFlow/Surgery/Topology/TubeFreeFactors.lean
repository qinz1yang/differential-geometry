module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCoreNeighborhood
public import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapChildGeometry
public import DifferentialGeometry.Topology.VanKampen.ConnectedSumNeckHomotopy
public import DifferentialGeometry.Topology.VanKampen.FreeFactors.StarCoverGroups
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplicityFrontierReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCapFreeFactor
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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

section ChildCapGroupsMerge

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

end
end ChildCapGroupsMerge

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem puncturedCore_componentIn_freeFactor {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
    (T : TubeSystem M) (hopen : ∀ a, IsOpen (T.removedBand a))
    {x : M} (hx : x ∈ T.puncturedCore) :
    DifferentialGeometry.GroupTheory.IsFreeFactor
      (FundamentalGroup ↥(connectedComponentIn T.puncturedCore x)
        ⟨x, mem_connectedComponentIn hx⟩) (FundamentalGroup M x) := by
  let : SimplyConnectedSpace (Sphere 2) := sphereTwoSimplyConnectedSpace
  let c := fun a => T.middleSphereCollar a (hopen a)
  have he : (⋃ a, Set.range (fun y : Sphere 2 =>
      T.tube a (y, (⟨0, by norm_num⟩ : Icc (-2 : ℝ) 2))))ᶜ = T.puncturedCore := by
    rw [T.puncturedCore_eq_compl_iUnion_middleSphereCollar_zero_range hopen]
    simp only [T.middleSphereCollar_zero]
  have h := DifferentialGeometry.Topology.isFreeFactor_compl_iUnion c
    (T.pairwise_disjoint_middleSphereCollar_range hopen) (x := x) (by rw [he]; exact hx)
  let E := Homeomorph.setCongr (congrArg (fun A : Set M => connectedComponentIn A x) he)
  let z := (⟨x, mem_connectedComponentIn (show x ∈ _ from he.symm ▸ hx)⟩ :
    ↥(connectedComponentIn (⋃ a, Set.range (fun y : Sphere 2 =>
      T.tube a (y, (⟨0, by norm_num⟩ : Icc (-2 : ℝ) 2))))ᶜ x))
  let f := fundamentalGroupMulEquivOfHomotopyEquiv E.toHomotopyEquiv z (E z) rfl
  exact h.congr f (MulEquiv.refl _)

theorem puncturedCore_componentCarrier_freeFactor {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
    (T : TubeSystem M) (hopen : ∀ a, IsOpen (T.removedBand a)) (x : T.puncturedCore) :
    DifferentialGeometry.GroupTheory.IsFreeFactor
      (FundamentalGroup (ComponentCarrier (ConnectedComponents.mk x)) ⟨x, rfl⟩)
      (FundamentalGroup M x.val) := by
  have he : ({y : T.puncturedCore | ConnectedComponents.mk y = ConnectedComponents.mk x} :
      Set T.puncturedCore) = connectedComponent x := by
    ext y
    exact ConnectedComponents.coe_eq_coe'
  let E := (Homeomorph.setCongr he).trans (connectedComponentHomeomorphConnectedComponentIn x.property)
  let z : ComponentCarrier (ConnectedComponents.mk x) := ⟨x, rfl⟩
  let f := fundamentalGroupMulEquivOfHomotopyEquiv E.toHomotopyEquiv z (E z) rfl
  exact (puncturedCore_componentIn_freeFactor T hopen x.property).congr f.symm (MulEquiv.refl _)

theorem child_freeFactor_parent {P Q D N : OrientedThreeStage.{u}}
    (E : SmoothCutCapTransition P Q D N) (c : ConnectedComponents Q.Carrier)
    (z : E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c))
    (y : SmoothCutCapTransition.ChildCarrier c) :
    DifferentialGeometry.GroupTheory.IsFreeFactor (FundamentalGroup (SmoothCutCapTransition.ChildCarrier c) y)
      (FundamentalGroup (P.component (E.childParent c)).Carrier
        ⟨z.val.val, E.puncturedCoreComponent_mem_parent c z⟩) := by
  let : LocallyPathConnectedSpace P.Carrier :=
    ChartedSpace.locallyPathConnectedSpace ThreeSpace P.Carrier
  let : PathConnectedSpace (ComponentCarrier (E.childParent c)) :=
    pathConnectedSpace_componentCarrier_of_locallyPathConnected (E.childParent c)
  let : LocallyPathConnectedSpace (ComponentCarrier (E.childParent c)) :=
    ChartedSpace.locallyPathConnectedSpace ThreeSpace (P.component (E.childParent c)).Carrier
  let T := E.trace.tubes.component (E.childParent c)
  let x := E.puncturedCoreComponentIntoParent c z
  have h := puncturedCore_componentCarrier_freeFactor T
    (E.component_removedBand_isOpen (E.childParent c)) x
  let H := E.puncturedCoreComponentHomeomorphParentComponent c z
  let f := fundamentalGroupMulEquivOfHomotopyEquiv H.toHomotopyEquiv z (H z) rfl
  obtain ⟨a⟩ := child_fundamentalGroup_equiv_puncturedCore E c z y
  exact h.congr ((a.trans f).symm) (MulEquiv.refl _)

theorem smooth_retained_freeFactor {P Q D N : OrientedThreeStage.{u}}
    (E : SmoothCutCapTransition P Q D N) (q : Q.Carrier) :
    ∃ p : P.Carrier, DifferentialGeometry.GroupTheory.IsFreeFactor (FundamentalGroup Q.Carrier q)
      (FundamentalGroup P.Carrier p) := by
  let c := ConnectedComponents.mk q
  let H := E.trace.tubes.puncturedCoreComponentHomotopyEquivCoreComponent
    E.tube_smooth (E.childCoreComponent c)
  let : PathConnectedSpace (E.ChildCore c) := SmoothCutCapTransition.pathConnectedSpace_childCore E c
  let x : E.ChildCore c := Classical.choice inferInstance
  let z := H.invFun x
  let y : SmoothCutCapTransition.ChildCarrier c := ⟨q, rfl⟩
  have h := child_freeFactor_parent E c z y
  let a := componentFundamentalGroupEquiv Q.toClosedOrientedManifold c y
  let b := componentFundamentalGroupEquiv P.toClosedOrientedManifold (E.childParent c)
    ⟨z.val.val, E.puncturedCoreComponent_mem_parent c z⟩
  exact ⟨z.val.val, h.congr a b⟩

end DifferentialGeometry.RicciFlow.Surgery
