module

public import DifferentialGeometry.Topology.FundamentalGroup.Retraction
public import DifferentialGeometry.Topology.FundamentalGroup.CommutativeCover
public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.Commutative
public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.GraphOfGroupsIndecomposable
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MultiSeamInjective
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryGeneration
public import DifferentialGeometry.Topology.VanKampen.AmalgamatedProduct
public import DifferentialGeometry.Topology.FundamentalGroup.BasedMapComposition
public import DifferentialGeometry.Topology.FundamentalGroup.Torus
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

@[expose] public section

set_option autoImplicit false

noncomputable section
open CategoryTheory DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.VanKampen
open DifferentialGeometry.Topology (torusFundamentalGroup)
open scoped Topology ContinuousMap

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

section Groups

def IndecomposableNoncyclic (H : Type*) [Group H] : Prop :=
  DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FreelyIndecomposable H ∧ ¬ IsCyclic H

theorem IndecomposableNoncyclic.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (h : IndecomposableNoncyclic G) (e : G ≃* H) : IndecomposableNoncyclic H :=
  ⟨h.1.of_mulEquiv e, fun hc => h.2 (e.isCyclic.mpr hc)⟩

theorem indecomposableNoncyclic_torus (t : Torus) :
    IndecomposableNoncyclic (FundamentalGroup Torus t) := by
  let e := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected t (1, 1)).trans
    torusFundamentalGroup
  exact ⟨DifferentialGeometry.Topology.Algebra.Group.FreeProduct.commutative_freelyIndecomposable _
      (DifferentialGeometry.Topology.commute_torus t),
    fun hc => not_isCyclic_prod_of_infinite_nontrivial (Multiplicative ℤ) (Multiplicative ℤ)
      (e.isCyclic.mp hc)⟩

end Groups

section Maps
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

theorem indecomposableNoncyclic_iff_of_bijective (f : C(Y, Z)) (y : Y)
    (hb : Function.Bijective (FundamentalGroup.map f y)) :
    IndecomposableNoncyclic (FundamentalGroup Y y) ↔
      IndecomposableNoncyclic (FundamentalGroup Z (f y)) :=
  ⟨fun h => h.of_mulEquiv (MulEquiv.ofBijective _ hb),
    fun h => h.of_mulEquiv (MulEquiv.ofBijective _ hb).symm⟩

end Maps

section Regions
variable {M : Type u} [TopologicalSpace M]

def RegionFI (S : Set M) : Prop :=
  ∀ x : S, IndecomposableNoncyclic (FundamentalGroup S x)

theorem bijective_inclusion_of_isClopen {S S' : Set M} (h : S ⊆ S')
    (hcl : IsClopen (Subtype.val ⁻¹' S : Set S')) (x : S) :
    Function.Bijective (FundamentalGroup.map (inclusionMap h) x) :=
  bijective_fundamentalGroup_map_of_clopen_retract (inclusionMap h) (clopenRetraction S S' hcl x)
    (fun z => Subtype.ext (clopenRetraction_apply_of_mem S S' hcl x _ z.2)) _ hcl
    (fun y hy => Subtype.ext (clopenRetraction_apply_of_mem S S' hcl x y hy)) x x.2

theorem RegionFI.of_isClopen {S S' : Set M} (h : S ⊆ S')
    (hcl : IsClopen (Subtype.val ⁻¹' S : Set S')) (hS' : RegionFI S') : RegionFI S :=
  fun x => (indecomposableNoncyclic_iff_of_bijective _ x
    (bijective_inclusion_of_isClopen h hcl x)).mpr (hS' _)

theorem regionFI_of_forall_isClopen {S' : Set M}
    (h : ∀ x ∈ S', ∃ S ⊆ S', x ∈ S ∧ IsClopen (Subtype.val ⁻¹' S : Set S') ∧ RegionFI S) :
    RegionFI S' := by
  intro x
  obtain ⟨S, hS, hx, hcl, hfi⟩ := h x x.2
  exact (indecomposableNoncyclic_iff_of_bijective (inclusionMap hS) ⟨x, hx⟩
    (bijective_inclusion_of_isClopen hS hcl ⟨x, hx⟩)).mp (hfi ⟨x, hx⟩)

theorem regionFI_of_isPathConnected {S : Set M} (hS : IsPathConnected S) (x : S)
    (hx : IndecomposableNoncyclic (FundamentalGroup S x)) : RegionFI S := by
  have := isPathConnected_iff_pathConnectedSpace.mp hS
  exact fun y => hx.of_mulEquiv (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y)

theorem RegionFI.preimage {X S : Set M} (h : S ⊆ X) (hS : RegionFI S)
    (x : (Subtype.val ⁻¹' S : Set X)) :
    IndecomposableNoncyclic (FundamentalGroup (Subtype.val ⁻¹' S : Set X) x) :=
  (indecomposableNoncyclic_iff_of_bijective _ x
    (DifferentialGeometry.Topology.bijective_fundamentalGroupMap_homeomorph (preimageValHomeo X S h) x)).mpr (hS _)

theorem RegionFI.union_of_amalgam {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUpc : IsPathConnected U) (hVpc : IsPathConnected V) (hUVpc : IsPathConnected (U ∩ V))
    (f : C(Torus, M)) (hf : ∀ t, f t ∈ U ∩ V) (t₀ : Torus)
    (hsurj : Function.Surjective (FundamentalGroup.map (toSubset f (U ∩ V) hf) t₀))
    (hfU : InjInto U f) (hfV : InjInto V f) (hUfi : RegionFI U) (hVfi : RegionFI V) :
    RegionFI (U ∪ V) := by
  have hpi := pi1Injective_union_of_amalgam hU hV hUpc hVpc hUVpc f hf t₀ hsurj hfU hfV
  have hUX : U ⊆ U ∪ V := Set.subset_union_left
  have hVX : V ⊆ U ∪ V := Set.subset_union_right
  have hIX : U ∩ V ⊆ U ∪ V := Set.inter_subset_left.trans hUX
  have hU'o : IsOpen (Subtype.val ⁻¹' U : Set (U ∪ V : Set M)) :=
    hU.preimage continuous_subtype_val
  have hV'o : IsOpen (Subtype.val ⁻¹' V : Set (U ∪ V : Set M)) :=
    hV.preimage continuous_subtype_val
  have hcov : (Subtype.val ⁻¹' U : Set (U ∪ V : Set M)) ∪ Subtype.val ⁻¹' V = Set.univ :=
    Set.eq_univ_of_forall fun y => y.2
  have := pi1PathConnectedSpace_preimage hUpc hUX
  have := pi1PathConnectedSpace_preimage hVpc hVX
  have hI : PathConnectedSpace ↑((Subtype.val ⁻¹' U : Set (U ∪ V : Set M)) ∩
      Subtype.val ⁻¹' V) := pi1PathConnectedSpace_preimage hUVpc hIX
  let F := liftTo (U ∪ V) (U ∩ V) hIX f hf
  have hFs : Function.Surjective (FundamentalGroup.map F t₀) :=
    surjective_liftTo (U ∪ V) (U ∩ V) hIX f hf t₀ hsurj
  have hFU : Function.Injective (FundamentalGroup.map ((interToLeft
      (Subtype.val ⁻¹' U : Set (U ∪ V : Set M)) (Subtype.val ⁻¹' V)).comp F) t₀) :=
    (injective_liftTo_iff (U ∪ V) U hUX f (fun t => (hf t).1) t₀).mpr (hfU.2 t₀)
  have hFV : Function.Injective (FundamentalGroup.map ((interToRight
      (Subtype.val ⁻¹' U : Set (U ∪ V : Set M)) (Subtype.val ⁻¹' V)).comp F) t₀) :=
    (injective_liftTo_iff (U ∪ V) V hVX f (fun t => (hf t).2) t₀).mpr (hfV.2 t₀)
  have hl := injective_fundamentalGroup_map_of_comp_right F _ t₀ hFs hFU
  have hr := injective_fundamentalGroup_map_of_comp_right F _ t₀ hFs hFV
  let x₀ : ↑((Subtype.val ⁻¹' U : Set (U ∪ V : Set M)) ∩ Subtype.val ⁻¹' V) := F t₀
  have hφ := DifferentialGeometry.Topology.VanKampen.fundamentalGroupAmalgamation_injective _ _ x₀ hl hr
  have := DifferentialGeometry.Topology.nontrivial_torus t₀
  have hC : Nontrivial (FundamentalGroup ↑((Subtype.val ⁻¹' U : Set (U ∪ V : Set M)) ∩
      Subtype.val ⁻¹' V) (overlapBasepoint _ _ x₀.1 x₀.2)) :=
    DifferentialGeometry.Topology.nontrivial_of_injective_comp F _ t₀ hFU
  have hG : ∀ i, IndecomposableNoncyclic (fundamentalGroupFactor
      (Subtype.val ⁻¹' U : Set (U ∪ V : Set M)) (Subtype.val ⁻¹' V) x₀.1 x₀.2 i) := by
    intro i
    cases i
    · exact hUfi.preimage hUX _
    · exact hVfi.preimage hVX _
  have hPI : DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FreelyIndecomposable (fundamentalGroupAmalgamatedProduct
      (Subtype.val ⁻¹' U : Set (U ∪ V : Set M)) (Subtype.val ⁻¹' V) x₀.1 x₀.2) :=
    DifferentialGeometry.Topology.Algebra.Group.FreeProduct.freelyIndecomposable_pushout _ hφ (fun i => (hG i).1) (fun i => (hG i).2)
  let e := fundamentalGroupEquivAmalgamatedProduct _ _ hU'o hV'o hcov x₀.1 x₀.2
  let u₀ : ↑(U ∩ V) := ⟨f t₀, hf t₀⟩
  have hX : IndecomposableNoncyclic (FundamentalGroup (U ∪ V : Set M) x₀.1) :=
    ⟨hPI.of_mulEquiv e, DifferentialGeometry.Topology.Group.not_isCyclic_of_injective
      (FundamentalGroup.map (pi1InclusionMap hpi.1.1) (interToLeft U V u₀))
      (hpi.1.2 (interToLeft U V u₀)) (hUfi (interToLeft U V u₀)).2⟩
  exact regionFI_of_isPathConnected (hUpc.union hVpc ⟨f t₀, (hf t₀).1, (hf t₀).2⟩) _ hX

theorem RegionFI.union_of_hnn {A V N₀ N₁ : Set M} (hA : IsOpen A) (hV : IsOpen V)
    (hApc : IsPathConnected A) (hVpc : IsPathConnected V) (hN : A ∩ V = N₀ ∪ N₁)
    (hN₀ : IsOpen N₀) (hN₁ : IsOpen N₁) (hdisj : Disjoint N₀ N₁)
    (hN₀pc : IsPathConnected N₀) (hN₁pc : IsPathConnected N₁) (f₀ f₁ : C(Torus, M))
    (hf₀ : ∀ t, f₀ t ∈ A ∩ V) (hf₁ : ∀ t, f₁ t ∈ A ∩ V) (t₀ : Torus) (hf₀N : f₀ t₀ ∈ N₀)
    (hf₁N : f₁ t₀ ∈ N₁)
    (hb₀ : Function.Bijective (FundamentalGroup.map (toSubset f₀ (A ∩ V) hf₀) t₀))
    (hb₀V : Function.Bijective (FundamentalGroup.map (toSubset f₀ V (fun t => (hf₀ t).2)) t₀))
    (hs₁ : Function.Surjective (FundamentalGroup.map (toSubset f₁ (A ∩ V) hf₁) t₀))
    (hi₁V : InjInto V f₁) (hi₀A : InjInto A f₀) (hi₁A : InjInto A f₁) (hAfi : RegionFI A) :
    RegionFI (A ∪ V) := by
  have hpi := pi1Injective_union_of_hnn hA hV hApc hVpc hN hN₀ hN₁ hdisj hN₀pc hN₁pc
    f₀ f₁ hf₀ hf₁ t₀ hf₀N hf₁N hb₀ hb₀V hs₁ hi₁V hi₀A hi₁A
  have hAX : A ⊆ A ∪ V := Set.subset_union_left
  have hVX : V ⊆ A ∪ V := Set.subset_union_right
  have hIX : A ∩ V ⊆ A ∪ V := Set.inter_subset_left.trans hAX
  let F₀ := liftTo (A ∪ V) (A ∩ V) hIX f₀ hf₀
  let F₁ := liftTo (A ∪ V) (A ∩ V) hIX f₁ hf₁
  have hF₀ := bijective_liftTo (A ∪ V) (A ∩ V) hIX f₀ hf₀ t₀ hb₀
  have hF₁ := surjective_liftTo (A ∪ V) (A ∩ V) hIX f₁ hf₁ t₀ hs₁
  have hsplit : ∀ y : M, y ∈ A ∩ V → (y ∈ N₀ ↔ y ∉ N₁) := fun y hy => by
    rw [hN] at hy
    rcases hy with h0 | h1
    · exact ⟨fun _ h1 => hdisj.le_bot ⟨h0, h1⟩, fun _ => h0⟩
    · exact ⟨fun h0 => (hdisj.le_bot ⟨h0, h1⟩).elim, fun h => (h h1).elim⟩
  have hfar : Function.Injective (FundamentalGroup.map ((interToRight
      (Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) (Subtype.val ⁻¹' V)).comp F₁) t₀) :=
    (injective_liftTo_iff (A ∪ V) V hVX f₁ (fun t => (hf₁ t).2) t₀).mpr (hi₁V.2 t₀)
  let K : TwoComponentCover (Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) (Subtype.val ⁻¹' V) :=
    { left_connected := pi1PathConnectedSpace_preimage hApc hAX
      right_connected := pi1PathConnectedSpace_preimage hVpc hVX
      isOpen_left := hA.preimage continuous_subtype_val
      isOpen_right := hV.preimage continuous_subtype_val
      cover := Set.eq_univ_of_forall fun y => y.2
      base := F₀ t₀
      far := F₁ t₀
      not_joined := pi1Not_joined_of_separated
        ⟨fun y : ↑((Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) ∩ Subtype.val ⁻¹' V) => y.1.1,
          continuous_subtype_val.comp continuous_subtype_val⟩ hN₀ hN₁ hdisj
        (fun y => hN ▸ y.2) hf₀N hf₁N
      joined := fun a => by
        have ha : (a : M) ∈ A ∩ V := a.2
        have hsub : ∀ N : Set M, N ⊆ A ∩ V → (Subtype.val ⁻¹' N : Set (A ∪ V : Set M)) ⊆
            (Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) ∩ Subtype.val ⁻¹' V :=
          fun N hNs y hy => hNs hy
        have hN₀s : N₀ ⊆ A ∩ V := hN ▸ Set.subset_union_left
        have hN₁s : N₁ ⊆ A ∩ V := hN ▸ Set.subset_union_right
        by_cases h0 : (a : M) ∈ N₀
        · exact Or.inl ((((hN₀pc.preimage_coe (hN₀s.trans hIX)).joinedIn _ hf₀N _ h0).mono
            (hsub N₀ hN₀s)).joined_subtype)
        · have h1 : (a : M) ∈ N₁ := by
            by_contra h1
            exact h0 ((hsplit _ ha).mpr h1)
          exact Or.inr ((((hN₁pc.preimage_coe (hN₁s.trans hIX)).joinedIn _ hf₁N _ h1).mono
            (hsub N₁ hN₁s)).joined_subtype)
      right_bijective := DifferentialGeometry.Topology.bijective_fundamentalGroup_map_of_comp_right F₀ _ t₀ hF₀
        (bijective_liftTo (A ∪ V) V hVX f₀ (fun t => (hf₀ t).2) t₀ hb₀V)
      left_injective := injective_fundamentalGroup_map_of_comp_right F₀ _ t₀ hF₀.2
        ((injective_liftTo_iff (A ∪ V) A hAX f₀ (fun t => (hf₀ t).1) t₀).mpr (hi₀A.2 t₀))
      left_injective_far := injective_fundamentalGroup_map_of_comp_right F₁ _ t₀ hF₁
        ((injective_liftTo_iff (A ∪ V) A hAX f₁ (fun t => (hf₁ t).1) t₀).mpr (hi₁A.2 t₀))
      right_injective_far := injective_fundamentalGroup_map_of_comp_right F₁ _ t₀ hF₁ hfar }
  have := DifferentialGeometry.Topology.nontrivial_torus t₀
  have hD : Nontrivial (FundamentalGroup ↑((Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) ∩
      Subtype.val ⁻¹' V) K.far) := DifferentialGeometry.Topology.nontrivial_of_injective_comp F₁ _ t₀ hfar
  have hR : Nontrivial K.rightEdge.range :=
    (MonoidHom.ofInjective K.rightEdge_injective).symm.toEquiv.nontrivial
  have hG : IndecomposableNoncyclic (FundamentalGroup (Subtype.val ⁻¹' A : Set (A ∪ V : Set M))
      (interToLeft _ _ K.base)) := hAfi.preimage hAX _
  let u₀ : ↑(A ∩ V) := ⟨f₀ t₀, hf₀ t₀⟩
  have hX : IndecomposableNoncyclic (FundamentalGroup (A ∪ V : Set M)
      ((subsetToAmbient _) (interToLeft _ _ K.base))) :=
    ⟨(DifferentialGeometry.Topology.Algebra.Group.FreeProduct.freelyIndecomposable_hnnExtension K.edgePairing hG.1 hG.2).of_mulEquiv
      K.equivExtension.symm,
      DifferentialGeometry.Topology.Group.not_isCyclic_of_injective
        (FundamentalGroup.map (pi1InclusionMap hpi.1) (interToLeft A V u₀))
        (hpi.2 (interToLeft A V u₀)) (hAfi (interToLeft A V u₀)).2⟩
  have hpc : IsPathConnected (A ∪ V) :=
    hApc.union hVpc ⟨f₀ t₀, (hf₀ t₀).1, (hf₀ t₀).2⟩
  exact regionFI_of_isPathConnected hpc _ hX

end Regions

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
