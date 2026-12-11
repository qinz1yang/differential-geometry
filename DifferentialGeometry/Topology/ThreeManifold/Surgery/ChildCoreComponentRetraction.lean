module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemDeformationRetract
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.CappingCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds
public import DifferentialGeometry.Topology.VanKampen.HomotopyRetract

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

namespace TubeSystem

section Component

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] (T : TubeSystem M)

def puncturedCoreComponent (c : ConnectedComponents ↥T.core) : Set ↥T.puncturedCore :=
  {u | ConnectedComponents.mk ⟨T.coreFun ((1 : I), (u : M)),
    T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩ = c}

omit [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem mem_puncturedCoreComponent_of_mem_connectedComponents
    {c : ConnectedComponents ↥T.core} {x : ↥T.core} (hx : ConnectedComponents.mk x = c) :
    (⟨(x : M), T.core_subset_puncturedCore x.2⟩ : ↥T.puncturedCore) ∈
      T.puncturedCoreComponent c := by
  have h : (⟨T.coreFun ((1 : I), (x : M)),
      T.coreFun_mem_core (p := ((1 : I), (x : M)))
        (T.core_subset_puncturedCore x.2)⟩ : ↥T.core) = x :=
    Subtype.ext (T.coreFun_eq_self_of_mem_core x.2 1)
  exact (Set.mem_ofPred (p := fun u : ↥T.puncturedCore =>
      ConnectedComponents.mk ⟨T.coreFun ((1 : I), (u : M)),
        T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩ = c)).mpr
    ((congrArg ConnectedComponents.mk h).trans hx)

omit [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem coreFun_mem_puncturedCoreComponent {c : ConnectedComponents ↥T.core} (s : I)
    {u : ↥T.puncturedCore} (h : u ∈ T.puncturedCoreComponent c) :
    (⟨T.coreFun (s, (u : M)), T.coreFun_mem_puncturedCore u.2⟩ : ↥T.puncturedCore) ∈
      T.puncturedCoreComponent c := by
  have hpt : (⟨T.coreFun ((1 : I), T.coreFun (s, (u : M))),
      T.coreFun_mem_core (p := ((1 : I), T.coreFun (s, (u : M))))
        (T.coreFun_mem_puncturedCore u.2)⟩ : ↥T.core) =
      ⟨T.coreFun ((1 : I), (u : M)),
        T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩ :=
    Subtype.ext (T.coreFun_one_comp_coreFun s (u : M))
  exact (Set.mem_ofPred (p := fun u : ↥T.puncturedCore =>
      ConnectedComponents.mk ⟨T.coreFun ((1 : I), (u : M)),
        T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩ = c)).mpr
    ((congrArg ConnectedComponents.mk hpt).trans ((Set.mem_ofPred (p := fun u : ↥T.puncturedCore =>
      ConnectedComponents.mk ⟨T.coreFun ((1 : I), (u : M)),
        T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩ = c)).mp h))

noncomputable def coreComponentInclusion (c : ConnectedComponents ↥T.core) :
    C(ComponentCarrier c, ↥(T.puncturedCoreComponent c)) where
  toFun v := ⟨⟨(v.1 : M), T.core_subset_puncturedCore v.1.2⟩,
    T.mem_puncturedCoreComponent_of_mem_connectedComponents v.2⟩
  continuous_toFun := by
    have h₁ : Continuous fun v : ComponentCarrier c => (v.1 : M) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (h₁.subtype_mk fun v => T.core_subset_puncturedCore v.1.2).subtype_mk
      fun v => T.mem_puncturedCoreComponent_of_mem_connectedComponents v.2

noncomputable def coreComponentRetraction
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    C(↥(T.puncturedCoreComponent c), ComponentCarrier c) where
  toFun u := ⟨⟨T.coreFun ((1 : I), (u.1 : M)),
    T.coreFun_mem_core (p := ((1 : I), (u.1 : M))) u.1.2⟩,
    (Set.mem_ofPred (p := fun u : ↥T.puncturedCore =>
      ConnectedComponents.mk ⟨T.coreFun ((1 : I), (u : M)),
        T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩ = c)).mp u.2⟩
  continuous_toFun := by
    have h₂ : Continuous fun u : ↥(T.puncturedCoreComponent c) => (u.1 : ↥T.puncturedCore) :=
      continuous_subtype_val
    have h₁ : Continuous fun u : ↥(T.puncturedCoreComponent c) => ((1 : I), u.1) :=
      continuous_const.prodMk h₂
    have hmain : Continuous fun u : ↥(T.puncturedCoreComponent c) =>
        T.coreFun ((1 : I), (u.1 : M)) :=
      Continuous.comp (T.continuous_coreFun hsm) h₁
    exact (hmain.subtype_mk fun u =>
      T.coreFun_mem_core (p := ((1 : I), (u.1 : M))) u.1.2).subtype_mk
      fun u => (Set.mem_ofPred (p := fun u : ↥T.puncturedCore =>
      ConnectedComponents.mk ⟨T.coreFun ((1 : I), (u : M)),
        T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩ = c)).mp u.2

omit [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem coreComponentRetraction_comp_coreComponentInclusion
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    (coreComponentRetraction T hsm c).comp (coreComponentInclusion T c) =
      ContinuousMap.id (ComponentCarrier c) := by
  ext v
  exact T.coreFun_eq_self_of_mem_core v.1.2 1

noncomputable def coreComponentHomotopy
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    ContinuousMap.Homotopy (ContinuousMap.id ↥(T.puncturedCoreComponent c))
      ((coreComponentInclusion T c).comp (coreComponentRetraction T hsm c)) where
  toFun p := ⟨⟨T.coreFun (p.1, (p.2.1 : M)), T.coreFun_mem_puncturedCore p.2.1.2⟩,
    T.coreFun_mem_puncturedCoreComponent p.1 p.2.2⟩
  continuous_toFun := by
    have h₂ : Continuous fun p : I × ↥(T.puncturedCoreComponent c) =>
        (p.2.1 : ↥T.puncturedCore) :=
      continuous_subtype_val.comp continuous_snd
    have h₁ : Continuous fun p : I × ↥(T.puncturedCoreComponent c) => (p.1, p.2.1) :=
      continuous_fst.prodMk h₂
    have hmain : Continuous fun p : I × ↥(T.puncturedCoreComponent c) =>
        T.coreFun (p.1, (p.2.1 : M)) :=
      Continuous.comp (T.continuous_coreFun hsm) h₁
    exact (hmain.subtype_mk fun p => T.coreFun_mem_puncturedCore p.2.1.2).subtype_mk
      fun p => T.coreFun_mem_puncturedCoreComponent p.1 p.2.2
  map_zero_left u := by
    apply Subtype.ext
    apply Subtype.ext
    exact T.coreFun_zero ((0 : I), (u.1 : M))
  map_one_left u := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

omit [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem coreComponentInclusion_comp_coreComponentRetraction_homotopic_id
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    ((coreComponentInclusion T c).comp (coreComponentRetraction T hsm c)).Homotopic
      (ContinuousMap.id ↥(T.puncturedCoreComponent c)) :=
  ⟨(coreComponentHomotopy T hsm c).symm⟩

noncomputable def puncturedCoreComponentHomotopyEquivCoreComponent
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    ↥(T.puncturedCoreComponent c) ≃ₕ ComponentCarrier c :=
  (Topology.VanKampen.homotopyEquivOfRetraction (coreComponentInclusion T c) (coreComponentRetraction T hsm c)
    (coreComponentRetraction_comp_coreComponentInclusion T hsm c)
    (coreComponentInclusion_comp_coreComponentRetraction_homotopic_id T hsm c)).symm

omit [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCoreComponent_iff_coreComponent
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    SimplyConnectedSpace ↥(T.puncturedCoreComponent c) ↔
      SimplyConnectedSpace (ComponentCarrier c) :=
  (puncturedCoreComponentHomotopyEquivCoreComponent T hsm c).simplyConnectedSpace_iff

omit [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem simplyConnectedSpace_coreComponent_of_puncturedCoreComponent
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core)
    (h : SimplyConnectedSpace ↥(T.puncturedCoreComponent c)) :
    SimplyConnectedSpace (ComponentCarrier c) :=
  (puncturedCoreComponentHomotopyEquivCoreComponent T hsm c).simplyConnectedSpace_iff.mp h

end Component

end TubeSystem

namespace Surgery.SmoothCutCapTransition

variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem simplyConnectedSpace_childCore_of_puncturedCoreComponent
    (c : ConnectedComponents Q.Carrier)
    (h : SimplyConnectedSpace
      ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c))) :
    SimplyConnectedSpace (E.ChildCore c) :=
  TubeSystem.simplyConnectedSpace_coreComponent_of_puncturedCoreComponent
    (T := E.trace.tubes) (fun a => E.tube_smooth a) (E.childCoreComponent c) h

noncomputable def childCoreInclusionRestrict (c : ConnectedComponents Q.Carrier)
    {U : Set (SmoothCutCapTransition.ChildCarrier c)} (hU : Set.range (E.childCoreInclusion c) ⊆ U) :
    C(E.ChildCore c, ↥U) :=
  ⟨fun x => ⟨E.childCoreInclusion c x, hU (Set.mem_range_self x)⟩,
    (E.childCoreInclusion c).continuous.subtype_mk _⟩

structure ChildCarrierCoreCapCover (c : ConnectedComponents Q.Carrier) : Type u where
  U : Set (SmoothCutCapTransition.ChildCarrier c)
  V : Set (SmoothCutCapTransition.ChildCarrier c)
  x₀ : SmoothCutCapTransition.ChildCarrier c
  isOpen_U : IsOpen U
  isOpen_V : IsOpen V
  cover : U ∪ V = univ
  mem_x₀_U : x₀ ∈ U
  mem_x₀_V : x₀ ∈ V
  core_subset_U : Set.range (E.childCoreInclusion c) ⊆ U
  cap_subset_V : (⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) ⊆ V
  simplyConnected_V : SimplyConnectedSpace ↥V
  pathConnected_inter : PathConnectedSpace ↥(U ∩ V)
  retraction : C(↥U, E.ChildCore c)
  retraction_comp_inclusion :
    retraction.comp (childCoreInclusionRestrict E c core_subset_U) =
      ContinuousMap.id (E.ChildCore c)
  inclusion_comp_retraction_homotopic :
    ((childCoreInclusionRestrict E c core_subset_U).comp retraction).Homotopic
      (ContinuousMap.id ↥U)

theorem childCarrierOpenCover_of_childCarrierCoreCapCover
    (hd : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
        E.ChildCarrierCoreCapCover c)
    (hcore : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
        SimplyConnectedSpace (E.ChildCore c)) :
    E.childCarrierOpenCover := by
  intro c hpar
  let d := hd c hpar
  have hUsc : SimplyConnectedSpace ↥d.U :=
    (Topology.VanKampen.homotopyEquivOfRetraction (childCoreInclusionRestrict E c d.core_subset_U) d.retraction
      d.retraction_comp_inclusion d.inclusion_comp_retraction_homotopic).simplyConnectedSpace_iff.mp
      (hcore c hpar)
  exact ⟨d.U, d.V, d.x₀, d.isOpen_U, d.isOpen_V, d.cover, d.mem_x₀_U, d.mem_x₀_V,
    d.core_subset_U, d.cap_subset_V, hUsc, d.simplyConnected_V, d.pathConnected_inter⟩

theorem child_simplyConnected_of_childCarrierCoreCapCover
    (hd : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
        E.ChildCarrierCoreCapCover c)
    (hpc : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace
        ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)))
    (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (Q.component c).Carrier :=
  E.child_simplyConnected_of_childCarrierOpenCover
    (E.childCarrierOpenCover_of_childCarrierCoreCapCover hd
      fun c _ => E.simplyConnectedSpace_childCore_of_puncturedCoreComponent c (hpc c)) c

end Surgery.SmoothCutCapTransition

end DifferentialGeometry.Topology.ThreeManifold
