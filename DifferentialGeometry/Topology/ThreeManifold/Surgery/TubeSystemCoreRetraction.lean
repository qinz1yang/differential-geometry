module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemDeformationRetract
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.VanKampen.HomotopyRetract
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

namespace TubeSystem

section Retraction

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] (T : TubeSystem M)

def coreInclusion : C(↥T.core, ↥T.puncturedCore) where
  toFun x := ⟨x.1, T.core_subset_puncturedCore x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def coreRetraction
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a)) :
    C(↥T.puncturedCore, ↥T.core) where
  toFun u := ⟨T.coreFun ((1 : I), (u : M)),
    T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩
  continuous_toFun := by
    have hpair : Continuous fun u : ↥T.puncturedCore => ((1 : I), u) :=
      (continuous_const : Continuous fun _ : ↥T.puncturedCore => (1 : I)).prodMk
        (continuous_id : Continuous fun u : ↥T.puncturedCore => u)
    have hmain : Continuous fun u : ↥T.puncturedCore => T.coreFun ((1 : I), (u : M)) :=
      Continuous.comp
        (g := fun p : I × ↥T.puncturedCore => T.coreFun (p.1, (p.2 : M)))
        (f := fun u : ↥T.puncturedCore => ((1 : I), u))
        (T.continuous_coreFun hsm) hpair
    exact hmain.subtype_mk _

omit [IsManifold ThreeModel ∞ M] in
theorem coreRetraction_comp_coreInclusion
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a)) :
    (coreRetraction T hsm).comp (coreInclusion T) = ContinuousMap.id ↥T.core := by
  ext x
  simpa [ContinuousMap.comp_apply, coreRetraction, coreInclusion]
    using T.coreFun_eq_self_of_mem_core x.2 1

def coreHomotopy
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a)) :
    ContinuousMap.Homotopy (ContinuousMap.id ↥T.puncturedCore)
      ((coreInclusion T).comp (coreRetraction T hsm)) where
  toFun p := ⟨T.coreFun (p.1, (p.2 : M)), T.coreFun_mem_puncturedCore p.2.2⟩
  continuous_toFun := (T.continuous_coreFun hsm).subtype_mk _
  map_zero_left u := Subtype.ext (T.coreFun_zero ((0 : I), (u : M)))
  map_one_left u := by
    apply Subtype.ext
    simp [ContinuousMap.comp_apply, coreRetraction, coreInclusion]

omit [IsManifold ThreeModel ∞ M] in
theorem coreInclusion_comp_coreRetraction_homotopic_id
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a)) :
    ((coreInclusion T).comp (coreRetraction T hsm)).Homotopic
      (ContinuousMap.id ↥T.puncturedCore) :=
  ⟨(coreHomotopy T hsm).symm⟩

noncomputable def puncturedCoreHomotopyEquivCore
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a)) :
    ↥T.puncturedCore ≃ₕ ↥T.core :=
  (Topology.VanKampen.homotopyEquivOfRetraction (coreInclusion T) (coreRetraction T hsm)
    (coreRetraction_comp_coreInclusion T hsm)
    (coreInclusion_comp_coreRetraction_homotopic_id T hsm)).symm

omit [IsManifold ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCore_iff_core
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a)) :
    SimplyConnectedSpace ↥T.puncturedCore ↔ SimplyConnectedSpace ↥T.core :=
  (puncturedCoreHomotopyEquivCore T hsm).simplyConnectedSpace_iff

end Retraction

section CoreFun

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

def tubeComponent (a : T.Index) : ConnectedComponents M :=
  ConnectedComponents.mk (T.tube a (DifferentialGeometry.Topology.sphereTwoNorth, ⟨0, by norm_num⟩))

theorem mk_tube_eq_tubeComponent (a : T.Index) (z : TubeDomain) :
    ConnectedComponents.mk (T.tube a z) = T.tubeComponent a := by
  let : ConnectedSpace (Sphere 2) :=
    inferInstanceAs (ConnectedSpace DifferentialGeometry.Topology.SphereTwo)
  let : ConnectedSpace (Icc (-2 : ℝ) 2) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  change ConnectedComponents.mk (T.tube a z) =
    ConnectedComponents.mk (T.tube a (DifferentialGeometry.Topology.sphereTwoNorth, ⟨0, by norm_num⟩))
  apply ConnectedComponents.coe_eq_coe'.mpr
  exact (isPreconnected_range (T.tube a).continuous).subset_connectedComponent
    (Set.mem_range_self (DifferentialGeometry.Topology.sphereTwoNorth, ⟨0, by norm_num⟩)) (Set.mem_range_self z)

theorem tubeComponent_eq_of_mem_range (p : ConnectedComponents M) {a : T.Index}
    {x : M} (hx : ConnectedComponents.mk x = p) (ha : x ∈ Set.range (T.tube a)) :
    T.tubeComponent a = p := by
  obtain ⟨z, rfl⟩ := ha
  exact (T.mk_tube_eq_tubeComponent a z).symm.trans hx

theorem mk_coreFun (s : I) (x : M) :
    ConnectedComponents.mk (T.coreFun (s, x)) = ConnectedComponents.mk x := by
  classical
  by_cases hx : ∃ a, x ∈ T.removedBand a
  · obtain ⟨a, ha⟩ := hx
    rw [T.coreFun_eq_of_mem_removedBand (p := (s, x)) ha]
    exact (T.mk_tube_eq_tubeComponent a _).trans
      (T.tubeComponent_eq_of_mem_range (ConnectedComponents.mk x) rfl
        (Set.image_subset_range (T.tube a) _ ha))
  · rw [T.coreFun_eq_self_of_not_mem (p := (s, x)) (fun a ha => hx ⟨a, ha⟩)]

end CoreFun

section EmptyIndex

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

theorem puncturedCore_eq_univ_of_isEmpty [IsEmpty T.Index] : T.puncturedCore = univ := by
  simp [puncturedCore]

noncomputable def puncturedCoreHomeomorphOfIsEmpty [IsEmpty T.Index] : ↥T.puncturedCore ≃ₜ M where
  toFun x := x.1
  invFun x := ⟨x, by rw [puncturedCore_eq_univ_of_isEmpty T]; trivial⟩
  left_inv x := Subtype.ext rfl
  right_inv x := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk fun x => by
    rw [puncturedCore_eq_univ_of_isEmpty T]
    trivial

theorem simplyConnectedSpace_puncturedCore_iff_of_isEmpty [IsEmpty T.Index] :
    SimplyConnectedSpace ↥T.puncturedCore ↔ SimplyConnectedSpace M :=
  (puncturedCoreHomeomorphOfIsEmpty T).toHomotopyEquiv.simplyConnectedSpace_iff

end EmptyIndex

end TubeSystem

end DifferentialGeometry.RicciFlow.Surgery.Topology
