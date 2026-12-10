module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Topology.ThreeManifold.CutCapFundamentalGroup
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Gluing
public import DifferentialGeometry.Topology.FundamentalGroup.Retraction
public import DifferentialGeometry.Topology.Manifold.Components
public import DifferentialGeometry.Topology.Manifold.ClosedBall.BallChart
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Defs
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CoreComponentGeometry
public import DifferentialGeometry.Topology.ThreeManifold.CapAnnulusInterior
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import DifferentialGeometry.Topology.VanKampen.EmbeddedCell
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryGeneration
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapComponentLabel
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreSelection
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingSphereTwoSidedCollar
public import DifferentialGeometry.Topology.ClopenSubtypeFrontier
public import DifferentialGeometry.Topology.VanKampen.SigmaBoundaryCollars
public import DifferentialGeometry.Topology.Sphere.SphereSimplyConnected
public import DifferentialGeometry.Topology.VanKampen.BoundaryCollarInjection
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

section capFundamentalGroup

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

def coreFundamentalGroupEquiv (x : T.core) :
    FundamentalGroup T.core x ≃* FundamentalGroup N.Carrier (C.coreInclusion x) :=
  MulEquiv.ofBijective _ (C.fundamentalGroup_map_coreInclusion_bijective x)

end DifferentialGeometry.Topology.SphericalCapping

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

def capFundamentalGroupEquiv (x : E.tubes.core) :
    FundamentalGroup E.tubes.core x ≃*
      FundamentalGroup E.capped.Carrier (E.capping.coreInclusion x) :=
  E.capping.coreFundamentalGroupEquiv x

def coreComponentCapMap (K : ConnectedComponents E.capped.Carrier) (x : E.tubes.core)
    (hx : ConnectedComponents.mk (E.capping.coreInclusion x) = K) :
    C(connectedComponent x, (E.capped.component K).Carrier) :=
  ⟨fun y => ⟨E.capping.coreInclusion y, E.coreInclusion_mem_componentSet K x hx y⟩,
    (E.capping.coreInclusion.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem fundamentalGroup_map_coreComponentCapMap_bijective
    (K : ConnectedComponents E.capped.Carrier) (x : E.tubes.core)
    (hx : ConnectedComponents.mk (E.capping.coreInclusion x) = K) (y : connectedComponent x) :
    Function.Bijective (FundamentalGroup.map (E.coreComponentCapMap K x hx) y) := by
  let _ := E.capping.locallyPathConnectedSpace_core
  let ιD : C(connectedComponent x, E.tubes.core) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιK : C((E.capped.component K).Carrier, E.capped.Carrier) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hsq : ιK.comp (E.coreComponentCapMap K x hx) = E.capping.coreInclusion.comp ιD := by
    ext
    rfl
  have hK : IsClopen (E.capped.componentSet K) :=
    ⟨E.capped.isClosed_componentSet K, E.capped.isOpen_componentSet K⟩
  have hcomp : Function.Bijective
      (FundamentalGroup.map (ιK.comp (E.coreComponentCapMap K x hx)) y) := by
    rw [hsq, Topology.fundamentalGroup_map_comp]
    exact (E.capping.fundamentalGroup_map_coreInclusion_bijective y.val).comp
      (SphericalCapping.bijective_map_val_of_isClopen isClopen_connectedComponent y)
  rw [Topology.fundamentalGroup_map_comp] at hcomp
  exact (Function.Bijective.of_comp_iff'
    (SphericalCapping.bijective_map_val_of_isClopen (U := E.capped.componentSet K) hK _)
      _).mp hcomp

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

end capFundamentalGroup

section finiteCoreCapComplement

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold.Attachment
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CutCapPortInjective.Surgery
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem radialCapBoundary_covers_sphere {L : ℝ} (hL : 0 < L)
    (x : {x : E3 // ‖x‖ ≤ L}) (hx : ‖x.val‖ = L) :
    x ∈ range (radialCapBoundary hL) := by
  let y : Metric.sphere (0 : E3) 1 := ⟨L⁻¹ • x.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL), hx, inv_mul_cancel₀ hL.ne']⟩
  refine ⟨y, Subtype.ext ?_⟩
  change L • (L⁻¹ • x.val) = x.val
  rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

variable {ι M : Type*} {precision : ι → ℝ} {L : ℝ}
variable (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, Injective (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

def finiteCapOpenInteriors : Set (Surgery.FiniteCapQuotient hL hδ f hf hdisj) :=
  Surgery.finiteCapInclusion hL hδ f hf hdisj '' {x : Surgery.IndexedCaps ι L | ‖x.2.val‖ < L}

theorem finiteCoreInclusion_range_eq_compl_openCaps :
    range (Surgery.finiteCoreInclusion hL hδ f hf hdisj) =
      (finiteCapOpenInteriors hL hδ f hf hdisj)ᶜ := by
  ext q
  constructor
  · intro hq
    rintro ⟨⟨b, x⟩, hx, he⟩
    exact Surgery.finiteCapInclusion_not_mem_core_of_norm_lt hL hδ f hf hdisj b x hx
      (he.symm ▸ hq)
  · intro hq
    have hcover := eq_univ_iff_forall.mp (Surgery.finiteCapQuotient_cover hL hδ f hf hdisj) q
    rcases hcover with ⟨⟨b, x⟩, rfl⟩ | hcore
    · have hnot : ¬ ‖x.val‖ < L := fun hx => hq ⟨⟨b, x⟩, hx, rfl⟩
      have hx : ‖x.val‖ = L := le_antisymm x.property (le_of_not_gt hnot)
      obtain ⟨y, rfl⟩ := radialCapBoundary_covers_sphere hL x hx
      exact ⟨Surgery.cuttingSphereAttachment hδ f hf hdisj ⟨b, y⟩,
        (Surgery.finiteCapQuotient_coherence hL hδ f hf hdisj ⟨b, y⟩).symm⟩
    · exact hcore

def finiteCoreHomeomorphCapComplement [Finite ι] [TopologicalSpace M] [T2Space M]
    (ho : ∀ i, _root_.Topology.IsOpenEmbedding (f i)) :
    Surgery.cutCore f ≃ₜ ↥((finiteCapOpenInteriors hL hδ f (fun i => (ho i).injective) hdisj)ᶜ) := by
  let j := Surgery.finiteCoreInclusion hL hδ f (fun i => (ho i).injective) hdisj
  let U := (finiteCapOpenInteriors hL hδ f (fun i => (ho i).injective) hdisj)ᶜ
  have hr : range j = U := finiteCoreInclusion_range_eq_compl_openCaps hL hδ f
    (fun i => (ho i).injective) hdisj
  have hm (p : Surgery.cutCore f) : j p ∈ U := hr ▸ mem_range_self p
  let F : Surgery.cutCore f → U := fun p => ⟨j p, hm p⟩
  have he : _root_.Topology.IsEmbedding F :=
    (Surgery.isClosedEmbedding_finiteCoreInclusion hL hδ f ho hdisj).isEmbedding.codRestrict U hm
  have hs : Surjective F := by
    intro q
    have hq : q.val ∈ range j := by
      rw [hr]
      exact q.property
    obtain ⟨p, hp⟩ := hq
    exact ⟨p, Subtype.ext hp⟩
  exact (Equiv.ofBijective F ⟨he.injective, hs⟩).toHomeomorphOfIsInducing he.isInducing

theorem finiteCoreHomeomorphCapComplement_apply [Finite ι] [TopologicalSpace M] [T2Space M]
    (ho : ∀ i, _root_.Topology.IsOpenEmbedding (f i)) (p : Surgery.cutCore f) :
    (finiteCoreHomeomorphCapComplement hL hδ f hdisj ho p).val =
      Surgery.finiteCoreInclusion hL hδ f (fun i => (ho i).injective) hdisj p := rfl

def finiteCoreComponentHomeomorphCapComplement [Finite ι] [TopologicalSpace M] [T2Space M]
    [LocallyPathConnectedSpace M]
    (ho : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (c : ConnectedComponents (Surgery.cutCore f)) :
    Surgery.retainedCore f {c} ≃ₜ
      {q : ↥((finiteCapOpenInteriors hL hδ f (fun i => (ho i).injective) hdisj)ᶜ) //
        Surgery.finiteCapComponentLabel hL hδ f ho hdisj q.val = c} :=
  (finiteCoreHomeomorphCapComplement hL hδ f hdisj ho).subtype (fun _ => Iff.rfl)

theorem finiteCoreComponentHomeomorphCapComplement_apply
    [Finite ι] [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    (ho : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (c : ConnectedComponents (Surgery.cutCore f)) (p : Surgery.retainedCore f {c}) :
    (finiteCoreComponentHomeomorphCapComplement hL hδ f hdisj ho c p).val.val =
      Surgery.finiteCoreInclusion hL hδ f (fun i => (ho i).injective) hdisj p.val := rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CutCapPortInjective.Surgery

end

end finiteCoreCapComplement

section cuttingSphereCollarSelection

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CutCapPortInjective.Surgery

abbrev _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CutCapPortInjective.CuttingSphereCollarSelection.S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
  [LocallyPathConnectedSpace M] {precision : ι → ℝ}

theorem cuttingSphereTwoSidedCollar_component_eq (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M)
    (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
    (b : ι × Bool) (y : CuttingSphereCollarSelection.S2) (t : ℝ) (ht : t ≤ 0) :
    ConnectedComponents.mk (⟨(Surgery.cuttingSphereTwoSidedCollar hδ f hf b).toFun (y, t),
      (Surgery.cuttingSphereTwoSidedCollar_mem_cutCore_iff hδ f hf hdisj b y t).mpr ht⟩ : Surgery.cutCore f) =
      Surgery.cuttingSphereComponent hδ f hf hdisj b := by
  let : LocallyPathConnectedSpace (Surgery.cutCore f) :=
    Surgery.cutCore_locallyPathConnectedSpace hδ f hf hdisj
  let : ConnectedSpace (Iic (0 : ℝ)) := isConnected_iff_connectedSpace.mp isConnected_Iic
  let c := Surgery.cuttingSphereTwoSidedCollar hδ f hf b
  let g : Iic (0 : ℝ) → Surgery.cutCore f := fun u =>
    ⟨c.toFun (y, u.val),
      (Surgery.cuttingSphereTwoSidedCollar_mem_cutCore_iff hδ f hf hdisj b y u.val).mpr u.property⟩
  have hg : Continuous g :=
    (c.isOpenEmbedding_toFun.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  have he : ConnectedComponents.mk (g ⟨t, ht⟩) =
      ConnectedComponents.mk (g ⟨0, (le_rfl : (0 : ℝ) ≤ 0)⟩) :=
    (ConnectedComponents.continuous_coe.comp hg).isConst_of_preconnectedSpace _ _
  have hz : g ⟨0, (le_rfl : (0 : ℝ) ≤ 0)⟩ =
      Surgery.cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩ :=
    Subtype.ext (c.zero_eq y)
  exact he.trans ((congrArg ConnectedComponents.mk hz).trans
    (Surgery.cuttingSphere_component_eq hδ f hf hdisj b y))

theorem cuttingSphereTwoSidedCollar_mem_selected_iff (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M)
    (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
    (R : Set (ConnectedComponents (Surgery.cutCore f))) (b : ι × Bool) (y : CuttingSphereCollarSelection.S2) (t : ℝ) :
    (Surgery.cuttingSphereTwoSidedCollar hδ f hf b).toFun (y, t) ∈
      (Subtype.val : Surgery.cutCore f → M) '' Surgery.retainedCore f R ↔
        t ≤ 0 ∧ Surgery.cuttingSphereComponent hδ f hf hdisj b ∈ R := by
  constructor
  · rintro ⟨p, hp, he⟩
    have ht : t ≤ 0 :=
      (Surgery.cuttingSphereTwoSidedCollar_mem_cutCore_iff hδ f hf hdisj b y t).mp (he ▸ p.property)
    refine ⟨ht, ?_⟩
    have hlabel := cuttingSphereTwoSidedCollar_component_eq hδ f hf hdisj b y t ht
    have hpoint : p = ⟨(Surgery.cuttingSphereTwoSidedCollar hδ f hf b).toFun (y, t),
        (Surgery.cuttingSphereTwoSidedCollar_mem_cutCore_iff hδ f hf hdisj b y t).mpr ht⟩ :=
      Subtype.ext he
    change ConnectedComponents.mk p ∈ R at hp
    rwa [hpoint, hlabel] at hp
  · rintro ⟨ht, hb⟩
    refine ⟨⟨_, (Surgery.cuttingSphereTwoSidedCollar_mem_cutCore_iff hδ f hf hdisj b y t).mpr ht⟩,
      ?_, rfl⟩
    change ConnectedComponents.mk _ ∈ R
    rwa [cuttingSphereTwoSidedCollar_component_eq hδ f hf hdisj b y t ht]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CutCapPortInjective.Surgery

end

end cuttingSphereCollarSelection

section selectedCoreBoundaryCollar

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CutCapPortInjective.Surgery

abbrev _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CutCapPortInjective.SelectedCoreBoundaryCollar.S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
  [LocallyPathConnectedSpace M] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

abbrev SelectedCuttingSpheres (R : Set (ConnectedComponents (Surgery.cutCore f))) :=
  Σ b : {b : ι × Bool // Surgery.cuttingSphereComponent hδ f hf hdisj b ∈ R}, (b, SelectedCoreBoundaryCollar.S2).2

def selectedCuttingSphereMap (R : Set (ConnectedComponents (Surgery.cutCore f))) :
    SelectedCuttingSpheres hδ f hf hdisj R → M :=
  fun p => Surgery.cuttingSphereMap hδ f ⟨p.1.val, p.2⟩

theorem frontier_selectedCore_subset_sphere_range
    (R : Set (ConnectedComponents (Surgery.cutCore f))) :
    frontier ((Subtype.val : Surgery.cutCore f → M) '' Surgery.retainedCore f R) ⊆
      range (selectedCuttingSphereMap hδ f hf hdisj R) := by
  intro x hx
  have h := DifferentialGeometry.Topology.frontier_subtype_image_subset_of_isClopen
    (Surgery.isClosed_cutCore f hf) (Surgery.isClopen_retained_discardedCore hδ f hf hdisj R).1 hx
  have hfront : x ∈ range (Surgery.cuttingSphereMap hδ f) := by
    rw [Surgery.range_cuttingSphereMap, ← Surgery.frontier_cutCore hδ f hf hdisj]
    exact h.1
  obtain ⟨⟨b, y⟩, he⟩ := hfront
  obtain ⟨p, hp, hpv⟩ := h.2
  have hp' : p = Surgery.cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩ :=
    Subtype.ext (hpv.trans he.symm)
  have hb : Surgery.cuttingSphereComponent hδ f hf hdisj b ∈ R :=
    (Surgery.cuttingSphere_mem_retainedCore_iff hδ f hf hdisj R b y).mp (hp' ▸ hp)
  exact ⟨⟨⟨b, hb⟩, y⟩, he⟩

def selectedCoreBoundaryCollar (R : Set (ConnectedComponents (Surgery.cutCore f))) :
    VanKampen.TwoSidedCollarSeparation.TwoSidedCollar (selectedCuttingSphereMap hδ f hf hdisj R) :=
  VanKampen.TwoSidedCollarSeparation.TwoSidedCollar.sigma
    (fun b : {b : ι × Bool // Surgery.cuttingSphereComponent hδ f hf hdisj b ∈ R} =>
      Surgery.cuttingSphereTwoSidedCollar hδ f hf b.val)
    (fun b c h => by
      have hbc : b.val ≠ c.val := fun he => h (Subtype.ext he)
      exact Surgery.pairwise_disjoint_cuttingSphereTwoSidedCollars hδ f hf hdisj hbc)

omit [Finite ι] [T2Space M] [LocallyPathConnectedSpace M] in
theorem selectedCoreBoundaryCollar_apply (R : Set (ConnectedComponents (Surgery.cutCore f)))
    (b : {b : ι × Bool // Surgery.cuttingSphereComponent hδ f hf hdisj b ∈ R})
    (y : SelectedCoreBoundaryCollar.S2) (t : ℝ) :
    (selectedCoreBoundaryCollar hδ f hf hdisj R).toFun (⟨b, y⟩, t) =
      (Surgery.cuttingSphereTwoSidedCollar hδ f hf b.val).toFun (y, t) := rfl

theorem selectedCoreBoundaryCollar_mem_iff (R : Set (ConnectedComponents (Surgery.cutCore f)))
    (p : SelectedCuttingSpheres hδ f hf hdisj R × ℝ) :
    (selectedCoreBoundaryCollar hδ f hf hdisj R).toFun p ∈
      (Subtype.val : Surgery.cutCore f → M) '' Surgery.retainedCore f R ↔ p.2 ≤ 0 := by
  rcases p with ⟨⟨b, y⟩, t⟩
  rw [selectedCoreBoundaryCollar_apply hδ f hf hdisj R b y t,
    cuttingSphereTwoSidedCollar_mem_selected_iff hδ f hf hdisj R b.val y t]
  exact and_iff_left b.property

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CutCapPortInjective.Surgery

end

end selectedCoreBoundaryCollar

section selectedCoreAmbientFundamentalGroup

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Geometry.Neck
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CutCapPortInjective.Surgery

private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
  [LocallyPathConnectedSpace M] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

omit [Finite ι] [T2Space M] [LocallyPathConnectedSpace M] in
private theorem selectedSphere_paths_thin (R : Set (ConnectedComponents (Surgery.cutCore f)))
    (x y : SelectedCuttingSpheres hδ f hf hdisj R) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  let B := {b : ι × Bool // Surgery.cuttingSphereComponent hδ f hf hdisj b ∈ R}
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  let : SimplyConnectedSpace S2 :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (by norm_num : 2 ≤ 2)
  let e : SelectedCuttingSpheres hδ f hf hdisj R ≃ₜ B × S2 := {
    toEquiv := Equiv.sigmaEquivProd B S2
    continuous_toFun := continuous_sigma (fun b => continuous_const.prodMk continuous_id)
    continuous_invFun := continuous_prod_of_discrete_left.mpr (fun b =>
      @continuous_sigmaMk B (fun b : B => S2) (fun b => inferInstance) b) }
  apply DifferentialGeometry.Topology.subsingleton_pathHomotopicQuotient_of_homotopyEquiv
    e.toHomotopyEquiv
  exact DifferentialGeometry.Topology.subsingleton_pathHomotopicQuotient_prod
    DifferentialGeometry.Topology.subsingleton_pathHomotopicQuotient_of_totallyDisconnected
    (fun x y => inferInstance)

def retainedCoreAmbientInclusion (R : Set (ConnectedComponents (Surgery.cutCore f))) :
    C(Surgery.retainedCore f R, M) :=
  ⟨fun p => p.val.val, continuous_subtype_val.comp continuous_subtype_val⟩

include hδ hf hdisj in
theorem injective_fundamentalGroup_retainedCoreAmbientInclusion
    (c : ConnectedComponents (Surgery.cutCore f)) (x : Surgery.retainedCore f {c}) :
    Injective (FundamentalGroup.map (retainedCoreAmbientInclusion f {c}) x) := by
  let K : Set M := (Subtype.val : Surgery.cutCore f → M) '' Surgery.retainedCore f {c}
  let e : Surgery.retainedCore f {c} ≃ₜ K :=
    _root_.Topology.IsEmbedding.subtypeVal.homeomorphImage (Surgery.retainedCore f {c})
  let : PathConnectedSpace (Surgery.retainedCore f {c}) :=
    Surgery.retainedCore_singleton_pathConnectedSpace hδ f hdisj hf c
  let : PathConnectedSpace K := e.pathConnectedSpace
  let d := selectedCoreBoundaryCollar hδ f hf hdisj {c}
  have hi := d.injective_fundamentalGroup_map_domain
    (Surgery.isClosed_retainedCore_ambient hδ f hf hdisj {c})
    (frontier_selectedCore_subset_sphere_range hδ f hf hdisj {c})
    (selectedCoreBoundaryCollar_mem_iff hδ f hf hdisj {c})
    (selectedSphere_paths_thin hδ f hf hdisj {c}) (e x)
  let emap : C(Surgery.retainedCore f {c}, K) := e
  let einv : C(K, Surgery.retainedCore f {c}) := e.symm
  have he := DifferentialGeometry.Topology.injective_fundamentalGroup_map_of_leftInverse
    emap einv e.left_inv x
  intro p q hpq
  apply he
  apply hi
  apply CategoryTheory.End.ext
  change (Path.Homotopic.Quotient.map p.toPath emap).map (VanKampen.subsetToAmbient K) =
    (Path.Homotopic.Quotient.map q.toPath emap).map (VanKampen.subsetToAmbient K)
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  exact congrArg CategoryTheory.End.asHom hpq

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CutCapPortInjective.Surgery

end

end selectedCoreAmbientFundamentalGroup


noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology ContinuousMap
universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.Surgery

def cutCapTubeCoordinate (z : bufferedCylinder 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-2 : ℝ) 2 :=
  (z.val.1, ⟨z.val.2, by
    have hz := z.property
    norm_num [bufferedCylinder] at hz
    exact ⟨hz.1.le, hz.2.le⟩⟩)

theorem cutCapTubeCoordinate_continuous : Continuous cutCapTubeCoordinate :=
  (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

theorem cutCapTubeCoordinate_isEmbedding : _root_.Topology.IsEmbedding cutCapTubeCoordinate := by
  let g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-2 : ℝ) 2) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    fun z => (z.1, z.2.val)
  have hg : Continuous g := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  apply _root_.Topology.IsEmbedding.of_comp cutCapTubeCoordinate_continuous hg
  change _root_.Topology.IsEmbedding (Subtype.val : bufferedCylinder 1 → _)
  exact _root_.Topology.IsEmbedding.subtypeVal

variable {M P : ClosedOrientedManifold.{u} 3}

def cutCapPortBufferedMap (T : SphericalTubeSystem M) (a : T.Index) :
    bufferedCylinder 1 → M.Carrier := T.tube a ∘ cutCapTubeCoordinate

theorem cutCapPortBufferedMap_range (T : SphericalTubeSystem M) (a : T.Index) :
    range (cutCapPortBufferedMap T a) =
      T.tube a '' {z | (-2 : ℝ) < z.2.val ∧ z.2.val < 2} := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨cutCapTubeCoordinate z, ?_, rfl⟩
    have hz := z.property
    norm_num [bufferedCylinder] at hz
    exact hz
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨(z.1, z.2.val), ?_⟩, ?_⟩
    · norm_num [bufferedCylinder]
      exact hz
    · apply congrArg (T.tube a)
      exact Prod.ext rfl (Subtype.ext rfl)

theorem cutCapPortBufferedMap_isOpenEmbedding (T : SphericalTubeSystem M) (a : T.Index) :
    _root_.Topology.IsOpenEmbedding (cutCapPortBufferedMap T a) := by
  refine ⟨(T.smooth a).isEmbedding.comp cutCapTubeCoordinate_isEmbedding, ?_⟩
  rw [cutCapPortBufferedMap_range]
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨z, hz, rfl⟩
  apply immersion_image_mem_nhds ((T.smooth a).isImmersion.isImmersionAt z)
  · simp [EuclideanSpace, Module.finrank_prod]
  · change z ∈ ((𝓡 2).prod (𝓡∂ 1)).interior
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-2 : ℝ) 2)
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior hz⟩
  · exact ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).mem_nhds hz

theorem cutCapPortBufferedMap_disjoint (T : SphericalTubeSystem M) :
    Pairwise (fun a b => Disjoint (range (cutCapPortBufferedMap T a))
      (range (cutCapPortBufferedMap T b))) := by
  intro a b hab
  apply (T.disjoint hab).mono
  · rintro y ⟨z, rfl⟩
    exact ⟨cutCapTubeCoordinate z, rfl⟩
  · rintro y ⟨z, rfl⟩
    exact ⟨cutCapTubeCoordinate z, rfl⟩

theorem cutCapPortBufferedCore_eq (T : SphericalTubeSystem M) :
    cutCore (cutCapPortBufferedMap T) = T.core := by
  apply congrArg compl
  congr 1
  ext a y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨cutCapTubeCoordinate z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨(z.1, z.2.val), ?_⟩, hz, ?_⟩
    · have hz' : -2 < z.2.val ∧ z.2.val < 2 :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      norm_num [bufferedCylinder]
      exact hz'
    · apply congrArg (T.tube a)
      exact Prod.ext rfl (Subtype.ext rfl)

def cutCapCoreHomeomorph (T : SphericalTubeSystem M) :
    T.core ≃ₜ cutCore (cutCapPortBufferedMap T) :=
  Homeomorph.setCongr (cutCapPortBufferedCore_eq T).symm

theorem cutCapCoreHomeomorph_val (T : SphericalTubeSystem M) (x : T.core) :
    (cutCapCoreHomeomorph T x).val = x.val := by
  simp [cutCapCoreHomeomorph, Homeomorph.setCongr]

def cutCapCoreComponentHomeomorph (T : SphericalTubeSystem M) (x : T.core) :
    connectedComponent x ≃ₜ
      retainedCore (cutCapPortBufferedMap T)
        {ConnectedComponents.mk (cutCapCoreHomeomorph T x)} := by
  let e := cutCapCoreHomeomorph T
  have hmem (y : connectedComponent x) :
      e y.val ∈ retainedCore (cutCapPortBufferedMap T) {ConnectedComponents.mk (e x)} := by
    change ConnectedComponents.mk (e y.val) = ConnectedComponents.mk (e x)
    exact ConnectedComponents.coe_eq_coe'.mpr
      (e.continuous.image_connectedComponent_subset x ⟨y.val, y.property, rfl⟩)
  have hinv (z : retainedCore (cutCapPortBufferedMap T) {ConnectedComponents.mk (e x)}) :
      e.symm z.val ∈ connectedComponent x := by
    have hz : z.val ∈ connectedComponent (e x) := ConnectedComponents.coe_eq_coe'.mp z.property
    have h := e.symm.continuous.image_connectedComponent_subset (e x) ⟨z.val, hz, rfl⟩
    rwa [e.symm_apply_apply] at h
  exact {
    toFun := fun y => ⟨e y.val, hmem y⟩
    invFun := fun z => ⟨e.symm z.val, hinv z⟩
    left_inv := fun y => Subtype.ext (e.symm_apply_apply y.val)
    right_inv := fun z => Subtype.ext (e.apply_symm_apply z.val)
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk hmem
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hinv }

def cutCapCoreComponentAmbient (T : SphericalTubeSystem M) (x : T.core) :
    C(connectedComponent x, M.Carrier) :=
  ⟨fun y => y.val.val, continuous_subtype_val.comp continuous_subtype_val⟩

theorem cutCapCoreComponentAmbient_injective (T : SphericalTubeSystem M)
    (x : T.core) (y : connectedComponent x) :
    Injective (FundamentalGroup.map (cutCapCoreComponentAmbient T x) y) := by
  let : LocallyPathConnectedSpace M.Carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.Carrier
  let e := cutCapCoreComponentHomeomorph T x
  let f : C(connectedComponent x, retainedCore (cutCapPortBufferedMap T)
      {ConnectedComponents.mk (cutCapCoreHomeomorph T x)}) := e
  let g : C(retainedCore (cutCapPortBufferedMap T)
      {ConnectedComponents.mk (cutCapCoreHomeomorph T x)}, connectedComponent x) := e.symm
  have he := injective_fundamentalGroup_map_of_leftInverse f g e.left_inv y
  have hi := CutCapPortInjective.Surgery.injective_fundamentalGroup_retainedCoreAmbientInclusion
    (fun a : T.Index => (by norm_num : (0 : ℝ) < 1)) (cutCapPortBufferedMap T)
    (cutCapPortBufferedMap_isOpenEmbedding T) (cutCapPortBufferedMap_disjoint T)
    (ConnectedComponents.mk (cutCapCoreHomeomorph T x)) (f y)
  have hcomp : cutCapCoreComponentAmbient T x =
      (CutCapPortInjective.Surgery.retainedCoreAmbientInclusion (cutCapPortBufferedMap T)
        {ConnectedComponents.mk (cutCapCoreHomeomorph T x)}).comp f := by
    ext z
    exact (cutCapCoreHomeomorph_val T z.val).symm
  rw [hcomp, fundamentalGroup_map_comp]
  exact hi.comp he

variable {Q : ConnectedClosedOrientedManifold.{u} 3}

def cutCapPortCoreLift (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (Geometrization.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) :
    C(Torus, X.tubes.core) := by
  have hmem (t : Torus) : G.seamTorus j t ∈ X.tubes.core := by
    intro ht
    simp only [mem_iUnion, SphericalTubeSystem.removedBand, mem_image] at ht
    obtain ⟨a, z, hz, he⟩ := ht
    have hreg : G.seamTorus j t ∈ X.tubes.surgeryRegion :=
      mem_iUnion.mpr ⟨a, z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, he⟩
    exact disjoint_left.mp havoid (mem_range_self t) hreg
  exact ⟨fun t => ⟨G.seamTorus j t, hmem t⟩, (G.seamTorus j).continuous.subtype_mk hmem⟩

def cutCapPortComponentLift (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (Geometrization.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) (t₀ : Torus) :
    C(Torus, connectedComponent (cutCapPortCoreLift X G j havoid t₀)) :=
  ⟨fun t => ⟨cutCapPortCoreLift X G j havoid t,
      (cutCapPortCoreLift X G j havoid).continuous.image_connectedComponent_subset t₀
        ⟨t, by simp only [PreconnectedSpace.connectedComponent_eq_univ, mem_univ], rfl⟩⟩,
    (cutCapPortCoreLift X G j havoid).continuous.subtype_mk _⟩

def cutCapPortCappedMap (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (Geometrization.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) (t₀ : Torus) :
    C(Torus, (X.capped.component (ConnectedComponents.mk
      (X.capping.coreInclusion (cutCapPortCoreLift X G j havoid t₀)))).Carrier) :=
  (X.coreComponentCapMap
    (ConnectedComponents.mk (X.capping.coreInclusion (cutCapPortCoreLift X G j havoid t₀)))
    (cutCapPortCoreLift X G j havoid t₀) rfl).comp
      (cutCapPortComponentLift X G j havoid t₀)

theorem cutCapPortComponentLift_ambient
    (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (Geometrization.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) (t₀ : Torus) :
    (cutCapCoreComponentAmbient X.tubes (cutCapPortCoreLift X G j havoid t₀)).comp
      (cutCapPortComponentLift X G j havoid t₀) = G.seamTorus j :=
  ContinuousMap.ext fun t => (rfl : G.seamTorus j t = G.seamTorus j t)

theorem cutCapPortCappedMap_inclusion
    (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (Geometrization.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) (t₀ : Torus) :
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C((X.capped.component (ConnectedComponents.mk
        (X.capping.coreInclusion (cutCapPortCoreLift X G j havoid t₀)))).Carrier,
          X.capped.Carrier)).comp (cutCapPortCappedMap X G j havoid t₀) =
            X.capping.coreInclusion.comp (cutCapPortCoreLift X G j havoid) :=
  ContinuousMap.ext fun t =>
    (rfl : X.capping.coreInclusion (cutCapPortCoreLift X G j havoid t) =
      X.capping.coreInclusion (cutCapPortCoreLift X G j havoid t))

theorem cutCapPortInjective_iff
    (X : SphericalCutCapTransition Q.toClosedOrientedManifold P)
    (G : TorusPresentation (Geometrization.carrier Q)) (j : Fin G.pairing.count)
    (havoid : Disjoint (range (G.seamTorus j)) X.tubes.surgeryRegion) (t₀ : Torus) :
    Injective (FundamentalGroup.map (G.seamTorus j) t₀) ↔
      Injective (FundamentalGroup.map (cutCapPortCappedMap X G j havoid t₀) t₀) := by
  let i := cutCapPortComponentLift X G j havoid t₀
  let x := cutCapPortCoreLift X G j havoid t₀
  let κ := X.coreComponentCapMap (ConnectedComponents.mk (X.capping.coreInclusion x)) x rfl
  have ha := cutCapCoreComponentAmbient_injective X.tubes x (i t₀)
  have hc := (X.fundamentalGroup_map_coreComponentCapMap_bijective
    (ConnectedComponents.mk (X.capping.coreInclusion x)) x rfl (i t₀)).injective
  rw [← cutCapPortComponentLift_ambient X G j havoid t₀]
  change Injective (FundamentalGroup.map ((cutCapCoreComponentAmbient X.tubes x).comp i) t₀) ↔
    Injective (FundamentalGroup.map (κ.comp i) t₀)
  rw [fundamentalGroup_map_comp, fundamentalGroup_map_comp]
  constructor
  · intro h
    have hi : Injective (FundamentalGroup.map i t₀) := by
      intro a b hab
      exact h (congrArg (FundamentalGroup.map (cutCapCoreComponentAmbient X.tubes x) (i t₀)) hab)
    exact hc.comp hi
  · intro h
    have hi : Injective (FundamentalGroup.map i t₀) := by
      intro a b hab
      exact h (congrArg (FundamentalGroup.map κ (i t₀)) hab)
    exact ha.comp hi

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
